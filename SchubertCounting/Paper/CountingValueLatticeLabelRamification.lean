module

public import SchubertCounting.Paper.CountingValueLatticeRamify
public import SchubertCounting.Paper.CountingResidueAlgebraic
public import SchubertCounting.Paper.CountingResidueAnchorIndependence

/-! # Ramification and residue fields in a realized label fiber -/

@[expose] public section

namespace Counting

open Matrix IsLocalRing BruhatIntervals.TypeA MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K Γ : Type*}
  [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
local notation "σ" => Fin (numParams a a' z)

/-- A chart solution satisfying a label's value equations has the label weight as
ramification index, and both residue fields identify with the constants. -/
theorem chart_label_ramification_residue (ν : AddValuation K (WithTop Γ))
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ i j, i < j → T i j = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    [Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range (fun e : LowerPos n => T e.row e.col))) K]
    (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (q j)) :
    let g (e : LowerPos n) := T e.row e.col
    let E₀ := IntermediateField.adjoin k (Set.range g)
    let E_q := IntermediateField.adjoin k (Set.range (Sum.elim g q))
    (fieldValueLattice ν (AddMonoidHom.id Γ) E₀).relIndex
      (fieldValueLattice ν (AddMonoidHom.id Γ) E_q) = L.weight ∧
      Nonempty (k ≃+* ResidueField (ν.toValuation.comap (algebraMap E₀ K)).valuationSubring) ∧
      Nonempty (k ≃+* ResidueField (ν.toValuation.comap (algebraMap E_q K)).valuationSubring) := by
  intro g E₀ E_q
  have hInd := Label.anchorParamValues_independent hL _ _ hω hCarry
  have hD := anchor_det_ne_of_chart_solution ν L hz hz' T hT hTn q hq hConst hInd
  rw [aeval_anchorDetOver] at hD
  obtain ⟨-, s, hs⟩ := (chartSolution_iff hz hz' hT (fun i => hTn (LowerPos.mk i i le_rfl))).mp hq
  exact ⟨chart_value_lattice_index ν (AddMonoidHom.id Γ) hConst hL g q s hs hD hTn hq.1 hω hCarry,
    ⟨independentlyValuedIntermediateResidue ν g hTn hConst hω E₀⟩,
    ⟨independentlyValuedIntermediateResidue ν g hTn hConst hω E_q⟩⟩

end Counting
