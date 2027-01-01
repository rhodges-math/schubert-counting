module

public import SchubertCounting.Paper.CountingSpanSwapAction
public import SchubertCounting.BruhatIntervals.Permutations.Realization

/-! # Lifting the symmetric group to invertible matrices and tensors -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA
open scoped TensorProduct

private theorem commute_of_two_involutions {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hab : (a * b) ^ 2 = 1) : Commute a b := by
  have hm : (a * b) * (a * b) = 1 := by simpa [pow_two] using hab
  have h := eq_inv_of_mul_eq_one_left hm
  change a * b = b * a
  simpa [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb] using h

private theorem involutive_palindrome {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) : (b * a * b) * (b * a * b) = 1 := by
  calc
    (b * a * b) * (b * a * b) = b * a * (b * b) * a * b := by simp only [mul_assoc]
    _ = b * (a * a) * b := by rw [hb, mul_one, mul_assoc b]
    _ = 1 := by rw [ha, mul_one, hb]

private theorem braid_of_order_three {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (h : (a * b) ^ 3 = 1) : a * b * a = b * a * b := by
  have hm : (a * b * a) * (b * a * b) = 1 := by simpa [pow_succ, mul_assoc] using h
  exact (eq_inv_of_mul_eq_one_left hm).trans
    (inv_eq_of_mul_eq_one_right (involutive_palindrome ha hb))

private theorem order_three_of_braid {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (h : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  calc
    (a * b) ^ 3 = (a * b * a) * (b * a * b) := by simp [pow_succ, mul_assoc]
    _ = 1 := by rw [h, involutive_palindrome ha hb]

variable {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The lifted adjacent swaps satisfy the type-A Coxeter relations. -/
theorem rowSwapPerm_liftable (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (m : ℕ) :
    (CoxeterMatrix.A m).IsLiftable (rowSwapPerm (n := m + 1) ν ψ) := by
  intro i j
  have hbase := simpleReflection_relation m i j
  let a := adjSwap (n := m + 1) i
  let b := adjSwap (n := m + 1) j
  let A := rowSwapPerm (n := m + 1) ν ψ i
  let B := rowSwapPerm (n := m + 1) ν ψ j
  change (a * b) ^ (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2)
    = 1 at hbase
  change (A * B) ^ (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2)
    = 1
  have ha : a * a = 1 := Equiv.swap_mul_self _ _
  have hb : b * b = 1 := Equiv.swap_mul_self _ _
  have hA : A * A = 1 := rowSwapPerm_mul_self (n := m + 1) ν ψ i
  have hB : B * B = 1 := rowSwapPerm_mul_self (n := m + 1) ν ψ j
  by_cases h : i = j
  · subst j
    simp [A, B, rowSwapPerm_mul_self]
  rw [ite_eq_right h] at hbase ⊢
  by_cases hn : j.val + 1 = i.val ∨ i.val + 1 = j.val
  · rw [ite_eq_left hn] at hbase ⊢
    have hbraid := braid_of_order_three ha hb hbase
    rcases hn with hji | hij
    · have hmatch : letterRight (n := m + 1) j = letterLeft (n := m + 1) i := Fin.ext hji
      exact order_three_of_braid hA hB (rowSwapPerm_braid ν ψ hmatch hbraid)
    · have hmatch : letterRight (n := m + 1) i = letterLeft (n := m + 1) j := Fin.ext hij
      exact order_three_of_braid hA hB (rowSwapPerm_braid ν ψ hmatch hbraid.symm).symm
  · rw [ite_eq_right hn] at hbase ⊢
    have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    have hn₁ : j.val + 1 ≠ i.val := fun he => hn (Or.inl he)
    have hn₂ : i.val + 1 ≠ j.val := fun he => hn (Or.inr he)
    have hd : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
    have hc := commute_of_two_involutions ha hb hbase
    calc
      (A * B) ^ 2 = A * (B * A) * B := by simp [pow_two, mul_assoc]
      _ = A * (A * B) * B := by rw [rowSwapPerm_mul_comm ν ψ hd hc]
      _ = 1 := by rw [← mul_assoc A A B, hA, one_mul, hB]

/-- The simultaneous permutation of rows and tensor translations. -/
noncomputable def rowPermutationLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) →* Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ ×
      (V ⊗[ℚ] V)) :=
  (coxeterSystem m).lift ⟨rowSwapPerm (n := m + 1) ν ψ, rowSwapPerm_liftable ν ψ m⟩

/-- On an adjacent transposition, the group lift gives the prescribed swap. -/
theorem rowPermutationLift_adjSwap (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (m : ℕ) (i : Fin m) :
    rowPermutationLift ν ψ m (adjSwap i) = rowSwapPerm (n := m + 1) ν ψ i := by
  have h : (coxeterSystem m).simple i = adjSwap (n := m + 1) i := coxeterSystem_simple m i
  rw [← h]
  exact (coxeterSystem m).lift_apply_simple (rowSwapPerm_liftable ν ψ m) i

end Counting
