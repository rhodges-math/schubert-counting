module

public import SchubertCounting.Paper.CountingResidueLabelNecessary
public import SchubertCounting.Paper.CountingResidueLabelRealization

/-! # The label count in arbitrary characteristic -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type} [Field k] [IsAlgClosed k]
  [Field K] [IsAlgClosed K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
local notation "σ" => Fin (numParams a a' z)

open Classical in
/-- A label's prescribed value fiber has determinant weight many chart solutions
when consistent and has no solutions when inconsistent. -/
theorem label_fiber_count
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j)) :
    let F := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r
    Finite F ∧ Nat.card F = if LabelConsistentAt (k := k) ν L hL T r then L.weight else 0 := by
  let F := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r
  change Finite F ∧ Nat.card F = if _ then _ else _
  by_cases hC : LabelConsistentAt (k := k) ν L hL T r
  · rw [ite_eq_left hC]
    have hc := card_label_fiber_of_consistent_at ν L hL hz hz' hdim hdimThird T hT hTn
      hω r hr hConst hCarry hC
    have hn : L.weight ≠ 0 := Int.natAbs_ne_zero.mpr hL.det_ne
    exact ⟨Nat.finite_of_card_ne_zero (hc.trans_ne hn), hc⟩
  · rw [ite_eq_right hC]
    let _ : IsEmpty F :=
      ⟨fun q => hC
        (label_consistent_at_of_chart_fiber ν L hL hz hz' T hT hTn hω r hr hConst hCarry q)⟩
    exact ⟨inferInstance, Nat.card_of_isEmpty⟩

open Classical in
/-- The label count for a balanced triple. The nonempty valuation fiber is realized
inside the original valued field. -/
theorem balanced_label_fiber_count
    (ν : AddValuation K (WithTop Γ)) (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (L : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (hL : L.IsLabel (Fin.revPerm * w))
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    ∃ r : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)) → K,
      (∀ i, r i ≠ 0) ∧
      (∀ e : LowerPos n, val0 ν (T e.row e.col) -
        val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j)) ∧
      let F := LabelValueFiber (a := Fin.revPerm * u) (a' := Fin.revPerm * v)
        (z := Fin.revPerm * w) ν.toValuation T r
      Finite F ∧ Nat.card F = if LabelConsistentAt (k := k) ν L hL T r then L.weight else 0 := by
  let g (e : LowerPos n) := T e.row e.col
  obtain ⟨r, hr, hCarry⟩ := exists_label_scaling_tuple ν L hL g hTn
  have hz := bruhatLE_rev_mul_iff.mpr hu
  have hz' := bruhatLE_rev_mul_iff.mpr hv
  refine ⟨r, hr, hCarry, ?_⟩
  exact label_fiber_count ν L hL hz hz' (card_allowedPos_add_numParams u v w hbal hz hz')
    (card_allowedPos_add_numParams_third u v w hbal hv) T hT hTn hω r hr hConst hCarry

end Counting
