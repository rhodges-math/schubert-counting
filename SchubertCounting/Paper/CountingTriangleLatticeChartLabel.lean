
module

public import SchubertCounting.Paper.CountingTriangleLatticeThreeGroups
public import SchubertCounting.Paper.CountingResidueAnchorIndependence

/-! # The value lattices attached to a labeled solution -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA MvPolynomial

variable {m : ℕ} {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- A solution in a labeled Monge fiber has both value-lattice indices equal to
the label weight. The triangle comes from the three chart representatives of the solution. -/
theorem chart_label_three_lattices (ν : AddValuation K (WithTop Γ))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (u v w : Equiv.Perm (Fin (m + 1)))
    (hbal : (permutationCoxeterSystem (m + 1)).length w =
      (permutationCoxeterSystem (m + 1)).length u + (permutationCoxeterSystem (m + 1)).length v)
    (hu : (permutationCoxeterSystem (m + 1)).BruhatLE u w)
    (hv : (permutationCoxeterSystem (m + 1)).BruhatLE v w)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hω : LinearIndependent ℚ (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col))) :
    let a := Fin.revPerm * u
    let a' := Fin.revPerm * v
    let z := Fin.revPerm * w
    let d := numParams a a' z
    let p (e : LowerPos (m + 1)) := g e.row e.col
    let ψ := AddMonoidHom.id Γ
    ∀ {q : Fin d → K} {L : Label (m + 1) d}, ChartSolution a a' z g q → L.IsLabel z →
      (∀ e, val0 ν (p e) - val0 ν (p (L.anchor e)) = ∑ i, L.row e i • val0 ν (q i)) →
      ∃ D : ThreeFlagSpanData ν ψ u v w g
          (chartMatrix a z (xPart (paramCount a z) q))
            (chartMatrix a' z (yPart (paramCount a z) q)),
        let Γ₀ := fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range p))
        let Γq := fieldValueLattice ν ψ (IntermediateField.adjoin k (Set.range (Sum.elim p q)))
        let ΓT := chartIntegralSpan
          (threeFlagValueList ν ψ D.firstPath D.secondPath D.thirdPath D.target.diagonal.val)
        Γq = Γ₀ ⊔ ΓT ∧ Γ₀.relIndex Γq = L.weight ∧ ΓT.relIndex Γq = L.weight ∧
          (Γ₀ = ΓT ↔ L.weight = 1) ∧ (L.weight ≠ 1 → ¬ Γ₀ ≤ ΓT ∧ ¬ ΓT ≤ Γ₀) := by

  intro a a' z d p ψ q L hq hL hCarry
  have hz : (permutationCoxeterSystem (m + 1)).BruhatLE z a := BruhatLE.rev_mul hu
  have hz' : (permutationCoxeterSystem (m + 1)).BruhatLE z a' := BruhatLE.rev_mul hv
  have hn (e : LowerPos (m + 1)) := hgz e.row e.col e.col_le_row
  have hi := Label.anchorParamValues_independent hL _ _ hω hCarry
  have hD := anchor_det_ne_of_chart_solution ν L hz hz' g hgl hn q hq hConst hi
  rw [aeval_anchorDetOver] at hD
  obtain ⟨_, s, hs⟩ := (chartSolution_iff hz hz' hgl (fun i => hgz i i le_rfl)).mp hq
  obtain ⟨hqz, b, hb, he⟩ := hq
  have hF := inRichardson_chartMatrix hz (isUnit_xPart (dx := paramCount a z) hqz)
  have hG := inRichardson_chartMatrix hz' (isUnit_yPart (dx := paramCount a z) hqz)
  obtain ⟨D⟩ := exists_threeFlagSpan ν ψ hbal hgl hgz hm hω hF hG hb he
  exact ⟨D, ThreeFlagSpanData.three_lattice_join_and_indices ν ψ hConst hu hv hgl hgz hm hω
    ⟨hqz, b, hb, he⟩ hL s hs hD hCarry D⟩

end Counting
