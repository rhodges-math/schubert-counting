import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! # Weights and their distribution in a product of labels -/

namespace Counting

open Matrix

private def boolTupleFinsetEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun f := Finset.univ.filter fun i => f i = true
  invFun S i := decide (i ∈ S)
  left_inv f := by
    funext i
    cases h : f i <;> simp [h]
  right_inv S := by
    ext i
    simp

private theorem boolTupleWeight_eq_pow (k : ℕ) (f : Fin k → Bool) :
    (∏ i, if f i = true then 2 else 1) = 2 ^ (boolTupleFinsetEquiv k f).card := by
  change (∏ i : Fin k, if f i = true then 2 else 1) =
    2 ^ (Finset.univ.filter fun i => f i = true).card
  rw [← Finset.prod_filter, Finset.prod_const]

/-- A product of `k` two-label sets of weights one and two has
`k.choose j` members of weight `2 ^ j`, and largest weight `2 ^ k`. -/
theorem labelProduct_weight_histogram {A B : Type*} (k : ℕ)
    (e : A ≃ (Fin k → B)) (base : B ≃ Bool) (weight : A → ℕ) (baseWeight : B → ℕ)
    (hBase : ∀ b, baseWeight b = if base b = true then 2 else 1)
    (hWeight : ∀ a, weight a = ∏ i, baseWeight (e a i)) :
    (∀ j, Nat.card {a // weight a = 2 ^ j} = k.choose j) ∧
      (∀ a, weight a ≤ 2 ^ k) ∧ ∃ a, weight a = 2 ^ k := by
  classical
  let sets := (e.trans (Equiv.piCongrRight (fun _ => base))).trans (boolTupleFinsetEquiv k)
  have hPow (a : A) : weight a = 2 ^ (sets a).card := by
    rw [hWeight]
    simp only [hBase]
    exact boolTupleWeight_eq_pow k (fun i => base (e a i))
  refine ⟨?_, ?_, ?_⟩
  · intro j
    let P := (Finset.univ : Finset (Fin k)).powersetCard j
    have hSlice (a : A) : weight a = 2 ^ j ↔ sets a ∈ P := by
      rw [hPow, Finset.mem_powersetCard]
      constructor
      · intro h
        exact ⟨Finset.subset_univ _, Nat.pow_right_injective (by decide : 2 ≤ 2) h⟩
      · intro h
        rw [h.2]
    have hCard := Nat.card_congr (sets.subtypeEquiv hSlice)
    rw [hCard, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro a
    rw [hPow]
    apply Nat.pow_le_pow_right (by decide)
    simpa only [Fintype.card_fin] using (sets a).card_le_univ
  · refine ⟨sets.symm Finset.univ, ?_⟩
    rw [hPow, Equiv.apply_symm_apply, Finset.card_univ, Fintype.card_fin]

end Counting
