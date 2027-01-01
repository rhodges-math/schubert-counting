module

public import SchubertCounting.Paper.CountingTriangleLatticeFields
public import SchubertCounting.Paper.CountingTriangleLatticeJoin

/-! # The triangle lattice of a solution lies in its value group -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {m : ℕ} {k K Γ V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

private theorem xPart_eq_extend {dx dy : ℕ} (q : Fin (dx + dy) → K) :
    xPart dx q = extendParams (fun i : Fin dx => q (Fin.castAdd dy i)) := by
  funext j
  by_cases hj : j < dx
  · have hd : j < dx + dy := by omega
    simp [xPart, extendParams, hj, hd, Fin.castAdd]
  · simp [xPart, extendParams, hj]

private theorem yPart_eq_extend {dx dy : ℕ} (q : Fin (dx + dy) → K) :
    yPart dx q = extendParams (fun i : Fin dy => q (Fin.natAdd dx i)) := by
  funext j
  by_cases hj : j < dy
  · have hd : dx + j < dx + dy := by omega
    simp [yPart, extendParams, hj, hd, Fin.natAdd]
  · have hd : ¬ dx + j < dx + dy := by omega
    simp [yPart, extendParams, hj, hd]

/-- In a chart solution the triangle generators are values of elements of the solution
field, and the two incidence chart parameter lists occur among those generators. -/
theorem ThreeFlagSpanData.triangle_lattice_field
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hgl : ∀ i j, i < j → g i j = 0)
    (hu : (permutationCoxeterSystem (m + 1)).BruhatLE u w)
    (hv : (permutationCoxeterSystem (m + 1)).BruhatLE v w) :
    let a := Fin.revPerm * u
    let a' := Fin.revPerm * v
    let z := Fin.revPerm * w
    ∀ {q : Fin (numParams a a' z) → K} (_hq : ∀ i, q i ≠ 0)
      (D : ThreeFlagSpanData ν ψ u v w g
        (chartMatrix a z (xPart (paramCount a z) q)) (chartMatrix a' z (yPart (paramCount a z) q))),
      let p (e : LowerPos (m + 1)) := g e.row e.col
      let E := IntermediateField.adjoin k (Set.range (Sum.elim p q))
      let T := chartIntegralSpan
        (threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val)
      T ≤ fieldValueLattice ν ψ E ∧ (∀ i, ψ (val0 ν (q i)) ∈ T) := by
  intro a a' z q hq D p E T
  let dx := paramCount a z
  let dy := paramCount a' z
  let x (i : Fin dx) := q (Fin.castAdd dy i)
  let y (i : Fin dy) := q (Fin.natAdd dx i)
  let F := chartMatrix a z (xPart dx q)
  let E₀ := IntermediateField.adjoin k (Set.range p)
  have hE : E₀ ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨Sum.inl i, rfl⟩
  have hQ (i) : q i ∈ E := IntermediateField.subset_adjoin k _ ⟨Sum.inr i, rfl⟩
  have hg (i j) : g i j ∈ E₀ := by
    by_cases h : j ≤ i
    · exact IntermediateField.subset_adjoin k _ ⟨LowerPos.mk i j h, rfl⟩
    · rw [hgl i j (lt_of_not_ge h)]
      exact E₀.zero_mem
  have hx (i) : x i ≠ 0 := hq _
  have hy (i) : y i ≠ 0 := hq _
  have hX : chartMatrix a z (extendParams x) = D.firstPath.repr * D.firstRight :=
    (congrArg (chartMatrix a z) (xPart_eq_extend q).symm).trans D.first_eq
  have hY : chartMatrix a' z (extendParams y) = D.secondPath.repr * D.secondRight :=
    (congrArg (chartMatrix a' z) (yPart_eq_extend q).symm).trans D.second_eq
  have ha : (permutationCoxeterSystem (m + 1)).BruhatLE z a := bruhatLE_rev_mul_iff.mpr hu
  have ha' : (permutationCoxeterSystem (m + 1)).BruhatLE z a' := bruhatLE_rev_mul_iff.mpr hv
  have hVF := D.firstPath.chart_omission_values ν ψ ha D.first_stays hx D.firstRightBorel hX
  have hVG := D.secondPath.chart_omission_values ν ψ ha' D.second_stays hy D.secondRightBorel hY
  have hF : D.firstPath.repr = F := calc
    _ = chartMatrix a z (extendParams x) := by
      rw [D.firstPath.repr_eq_chart D.first_stays]
      apply chartMatrix_congr' ha
      intro j hj
      have h := D.firstPath.chart_coefficient_eq ha D.first_stays hx D.firstRightBorel hX ⟨j, hj⟩
      change j < dx at hj
      simpa [extendParams, hj] using h.symm
    _ = _ := congrArg (chartMatrix a z) (xPart_eq_extend q).symm
  let q₀ (i : Fin (dx + dy)) : E := ⟨q i, hQ i⟩
  have hEF : (chartMatrix a z (xPart dx q₀)).map E.val.toRingHom = F := by
    rw [chartMatrix_map_hom, xPart_map_hom]
    rfl
  have hFmem (i j) : D.firstPath.repr i j ∈ E := by
    rw [hF, ← hEF]
    exact (chartMatrix a z (xPart dx q₀) i j).property
  obtain ⟨hZ, hΛ⟩ := D.third_omissions_mem hE hg hFmem
  have hVal (c : K) (hc : c ∈ E) (hn : c ≠ 0) :
      ψ (val0 ν c) ∈ fieldValueLattice ν ψ E :=
    (mem_fieldValueLattice ν ψ E _).mpr ⟨c, hc, hn, rfl⟩
  refine ⟨?_, ?_⟩
  · apply (AddSubgroup.closure_le _).mpr
    intro b hb
    change b
      ∈ threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val at hb
    simp only [threeFlagValueList, hVF, hVG, List.mem_append] at hb
    rcases hb with hf | hg' | hh | hdiag
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact hVal _ (hQ _) (hx i)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg'
      exact hVal _ (hQ _) (hy i)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hh
      exact hVal _ (hZ c hc) (omissionCoeffs_ne_zero D.thirdPath.staysNe hc)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hdiag
      exact hVal _ (hE (hΛ i)) (D.target.diagUnit.2 i).ne_zero
  · intro i
    apply AddSubgroup.subset_closure
    change ψ (val0 ν (q i)) ∈
      threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val
    simp only [threeFlagValueList, hVF, hVG, List.mem_append]
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin dx ⊕ Fin dy ≃ Fin (dx + dy)).surjective i
    cases j with
    | inl j => exact Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩)
    | inr j => exact Or.inr (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))

end Counting
