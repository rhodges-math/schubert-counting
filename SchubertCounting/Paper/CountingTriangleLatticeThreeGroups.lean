module

public import SchubertCounting.Paper.CountingTriangleLatticeValueGroup

/-! # The three value lattices of a solution carrying a label -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {m : ℕ} {k K Γ V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The solution value group is the join of the target lattice and the triangle lattice of
the solution.
Both indices are the label weight, and at higher weight the two lattices are incomparable. -/
theorem ThreeFlagSpanData.three_lattice_join_and_indices
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {u v w : Equiv.Perm (Fin (m + 1))}
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hu : (permutationCoxeterSystem (m + 1)).BruhatLE u w)
    (hv : (permutationCoxeterSystem (m + 1)).BruhatLE v w)
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    let a := Fin.revPerm * u
    let a' := Fin.revPerm * v
    let z := Fin.revPerm * w
    let d := numParams a a' z
    let p (e : LowerPos (m + 1)) := g e.row e.col
    ∀ {q : Fin d → K} {L : Label (m + 1) d}, ChartSolution a a' z g q → L.IsLabel z →
    ∀ s : AllowedPos z → K, (∀ e, p e = (paramMatrix a a' z q *ᵥ s) e) →
      ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det ≠ 0 →
      (∀ e, ψ (val0 ν (p e)) - ψ (val0 ν (p (L.anchor e))) =
        ∑ i, L.row e i • ψ (val0 ν (q i))) →
    ∀ D : ThreeFlagSpanData ν ψ u v w g
      (chartMatrix a z (xPart (paramCount a z) q)) (chartMatrix a' z (yPart (paramCount a z) q)),
    let Γ₀ := fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range p))
    let Γq := fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range (Sum.elim p q)))
    let ΓT := chartIntegralSpan
        (threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val)
    Γq = Γ₀ ⊔ ΓT ∧ Γ₀.relIndex Γq = L.weight ∧ ΓT.relIndex Γq = L.weight ∧
      (Γ₀ = ΓT ↔ L.weight = 1) ∧ (L.weight ≠ 1 → ¬ Γ₀ ≤ ΓT ∧ ¬ ΓT ≤ Γ₀) := by
  intro a a' z d p q L hq hL s hs hd hrow D Γ₀ Γq ΓT
  obtain ⟨hqn, b, hb, he⟩ := hq
  have hp (e : LowerPos (m + 1)) : p e ≠ 0 := hgz e.row e.col e.col_le_row
  obtain ⟨hT, hPar⟩ := D.triangle_lattice_field (k := k) hgl hu hv hqn
  have hsol := chart_field_value_lattice ν ψ hConst hL p q s hs hd hp hqn hi hrow
  have hJ : Γq = Γ₀ ⊔ ΓT := chart_three_lattice_join ν ψ p q hp hT hPar hsol
  have hweight : Γ₀.relIndex Γq = L.weight :=
    chart_value_lattice_index ν ψ hConst hL p q s hs hd hp hqn hi hrow
  have h₀ : Γ₀ = AddSubgroup.closure (Set.range fun e => ψ (val0 ν (p e))) :=
    fieldValueLattice_adjoin ν ψ hConst hp hi
  have hEq : Γ₀.relIndex (Γ₀ ⊔ ΓT) = ΓT.relIndex (Γ₀ ⊔ ΓT) := by
    rw [h₀]
    exact D.lattice_indices_eq hb he hgl hgz hm hi
  exact ⟨hJ, hweight, three_lattice_indices hJ hEq hweight⟩

end Counting
