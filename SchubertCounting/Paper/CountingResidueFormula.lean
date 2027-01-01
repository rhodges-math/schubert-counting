module

public import SchubertCounting.Paper.CountingResidueLabelCardinality

/-! # Summing the disjoint chart solution fibers -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type} [Field K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
local notation "σ" => Fin (numParams a a' z)

/-- Unique recovery of a valuation fiber gives a disjoint-union decomposition of
the chart solution set. -/
noncomputable def chartSolutionsEquivLabelFibers
    (ν : AddValuation K (WithTop Γ)) (T : Matrix (Fin n) (Fin n) K)
    {J : Type*} (r : J → σ → K)
    (hRecover : ∀ q : σ → K, ChartSolution a a' z T q →
      ∃! j, ∀ i, ν (q i) = ν (r j i)) :
    {q // ChartSolution a a' z T q} ≃
      Σ j, LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T (r j) := by
  classical
  let Q := {q // ChartSolution a a' z T q}
  let lab (q : Q) : J := (hRecover q.val q.property).exists.choose
  have hLab (q : Q) (j : J) : lab q = j ↔ ∀ i, ν (q.val i) = ν (r j i) := by
    have h := (hRecover q.val q.property).exists.choose_spec
    refine ⟨fun e => e ▸ h, fun he => ?_⟩
    obtain ⟨j₀, -, hj₀⟩ := hRecover q.val q.property
    exact (hj₀ (lab q) h).trans (hj₀ j he).symm
  refine (Equiv.sigmaFiberEquiv lab).symm.trans (Equiv.sigmaCongrRight fun j => ?_)
  exact ⟨fun q => ⟨q.val.val, q.val.property, (hLab q.val j).mp q.property⟩,
    fun q => ⟨⟨q.val, q.property.1⟩, (hLab _ j).mpr q.property.2⟩, fun _ => rfl, fun _ => rfl⟩

variable {k : Type} [Field k] [IsAlgClosed k] [IsAlgClosed K] [Algebra k K] [Module ℚ Γ]

/-- Once each solution recovers a unique label, summing the multiplicity-preserving
lift counts over the labels gives the chart cardinality in any characteristic. -/
theorem card_chartSolutions_eq_sum_label_weights
    (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    {J : Type*} [Fintype J] (L : J → Label n (numParams a a' z)) (hL : ∀ j, (L j).IsLabel z)
    (r : J → σ → K) (hr : ∀ j i, r j i ≠ 0)
    (hCarry : ∀ j (e : LowerPos n), val0 ν (T e.row e.col) -
      val0 ν (T ((L j).anchor e).row ((L j).anchor e).col) = ∑ i, (L j).row e i • val0 ν (r j i))
    (hCons : ∀ j, LabelConsistentAt (k := k) ν (L j) (hL j) T (r j))
    (hRecover : ∀ q : σ → K, ChartSolution a a' z T q →
      ∃! j, ∀ i, ν (q i) = ν (r j i)) :
    Finite {q // ChartSolution a a' z T q} ∧
      Nat.card {q // ChartSolution a a' z T q} = ∑ j, (L j).weight := by
  let F (j : J) := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T (r j)
  have hCard (j : J) : Nat.card (F j) = (L j).weight :=
    card_label_fiber_of_consistent_at ν (L j) (hL j) hz hz' hdim hdimThird
      T hT hTn hω (r j) (hr j) hConst (hCarry j) (hCons j)
  let _ (j : J) : Finite (F j) :=
    Nat.finite_of_card_ne_zero ((hCard j).trans_ne (Int.natAbs_ne_zero.mpr (hL j).det_ne))
  let e := chartSolutionsEquivLabelFibers ν T r hRecover
  refine ⟨Finite.of_equiv (Σ j, F j) e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun j _ => hCard j

end Counting
