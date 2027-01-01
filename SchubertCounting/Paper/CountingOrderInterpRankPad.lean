module

public import SchubertCounting.SkewFields.RightRank

/-! # Padding a rectangular rank query with zeros -/

@[expose] public section

namespace Counting.FPNormRank

open Matrix Module MulOpposite SkewFields

variable {E : Type*} [DivisionRing E] {m n N : ℕ}

/-- The padded square has the original entries in its upper-left corner. -/
def sampleRankPad (A : Matrix (Fin m) (Fin n) E) : Matrix (Fin N) (Fin N) E :=
  fun i j => if h : i.val < m ∧ j.val < n then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

private theorem samplePad_sum {V : Type*} [AddCommMonoid V] (hN : n ≤ N) (x : Fin n → V) :
    (∑ i : Fin N, if h : i.val < n then x ⟨i.val, h⟩ else 0) = ∑ i, x i := by
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
  let f (i : Fin N) := if h : i.val < n then x ⟨i.val, h⟩ else 0
  change (∑ i, f i) = _
  calc
    (∑ i, f i) = ∑ i, f (e i) := (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ i, x i := by
      rw [Fintype.sum_sum_type]
      have hL (i : Fin n) : f (e (.inl i)) = x i := by simp [f, e, i.isLt]
      have hR (i : Fin (N - n)) : f (e (.inr i)) = 0 := by simp [f, e]
      simp only [hL, hR, Finset.sum_const_zero, add_zero]

/-- Zero padding in either dimension preserves the right rank. -/
theorem sampleRankPad_rank (A : Matrix (Fin m) (Fin n) E) (hM : m ≤ N) (hN : n ≤ N) :
    rightRank (sampleRankPad (N := N) A) = rightRank A := by
  let lift : (Fin m → E) →ₗ[Eᵐᵒᵖ] (Fin N → E) :=
    { toFun := fun y i => if h : i.val < m then y ⟨i.val, h⟩ else 0
      map_add' := by intro x y; funext i; by_cases h : i.val < m <;> simp [h]
      map_smul' := by intro a y; funext i; by_cases h : i.val < m <;> simp [h] }
  have hInjective : Function.Injective lift := by
    intro x y h
    funext i
    have hEq := congrFun h (Fin.castLE hM i)
    simpa [lift, i.isLt] using hEq
  have hMul (x : Fin N → E) :
      sampleRankPad A *ᵥ x = lift (A *ᵥ (x ∘ Fin.castLE hN)) := by
    funext i
    by_cases hi : i.val < m
    · have hTerm (j : Fin N) :
          sampleRankPad (N := N) A i j * x j =
            if h : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, h⟩ * x j else 0 := by
        by_cases hj : j.val < n <;> simp [sampleRankPad, hi, hj]
      change (∑ j, sampleRankPad A i j * x j) = _
      simp only [hTerm, lift, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hi]
      exact samplePad_sum hN (fun j => A ⟨i.val, hi⟩ j * x (Fin.castLE hN j))
    · simp [sampleRankPad, Matrix.mulVec, dotProduct, lift, hi]
  have hRange : LinearMap.range (mulVecRight (sampleRankPad (N := N) A)) =
      (LinearMap.range (mulVecRight A)).map lift := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x ∘ Fin.castLE hN, rfl⟩, (hMul x).symm⟩
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      let X (i : Fin N) : E := if h : i.val < n then x ⟨i.val, h⟩ else 0
      have hx : X ∘ Fin.castLE hN = x := by funext j; simp [X, j.isLt]
      refine ⟨X, ?_⟩
      rw [mulVecRight_apply, hMul, hx]
      rfl
  rw [rightRank, hRange, ← (Submodule.equivMapOfInjective lift hInjective _).finrank_eq]
  rfl

end Counting.FPNormRank
