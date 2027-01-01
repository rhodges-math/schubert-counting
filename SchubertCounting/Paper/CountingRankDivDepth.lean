module

public import SchubertCounting.SchubertPolynomials.Divided.Words

/-!
# Bounds on sequences of internal divided differences

A polynomial has depth less than d if every length-d word from the allowed
positions kills it. The twisted product rule and the quotient identity make
depth minus one subadditive under multiplication.
-/

@[expose] public section

namespace Counting.RankExample

open MvPolynomial SchubertPolynomial

variable {R : Type*} [CommRing R]

/-- Every sequence of d allowed divided differences sends the polynomial to zero. -/
def DivDepth (allowed : ℕ+ → Prop) : ℕ → MvPolynomial ℕ+ R → Prop
  | 0, p => p = 0
  | d + 1, p => ∀ i, allowed i → DivDepth allowed d (dividedDifference R i p)

namespace DivDepth

variable {allowed : ℕ+ → Prop} {d : ℕ} {p q : MvPolynomial ℕ+ R}

/-- The zero polynomial has every depth bound. -/
theorem zero (d : ℕ) : DivDepth allowed d (0 : MvPolynomial ℕ+ R) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    intro i _
    rw [map_zero]
    exact ih

/-- The bound is preserved by addition. -/
theorem add (hp : DivDepth allowed d p) (hq : DivDepth allowed d q) :
    DivDepth allowed d (p + q) := by
  induction d generalizing p q with
  | zero => change p + q = 0; rw [show p = 0 from hp, show q = 0 from hq, add_zero]
  | succ d ih => intro i hi; rw [map_add]; exact ih (hp i hi) (hq i hi)

/-- The bound is preserved by negation. -/
theorem neg (hp : DivDepth allowed d p) : DivDepth allowed d (-p) := by
  induction d generalizing p with
  | zero => change -p = 0; rw [show p = 0 from hp, neg_zero]
  | succ d ih => intro i hi; rw [map_neg]; exact ih (hp i hi)

/-- The bound is preserved by subtraction. -/
theorem sub (hp : DivDepth allowed d p) (hq : DivDepth allowed d q) :
    DivDepth allowed d (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Increasing the depth bound by one preserves it. -/
theorem succ (hp : DivDepth allowed d p) : DivDepth allowed (d + 1) p := by
  induction d generalizing p with
  | zero => rw [show p = 0 from hp]; exact zero _
  | succ d ih => intro i hi; exact ih (hp i hi)

/-- A depth bound remains valid at each larger length. -/
theorem mono {e : ℕ} (hp : DivDepth allowed d p) (he : d ≤ e) : DivDepth allowed e p := by
  induction e, he using Nat.le_induction with
  | base => exact hp
  | succ e _ ih => exact ih.succ

private theorem dd_X_mul (k i : ℕ+) (hp : DivDepth allowed d p) :
    DivDepth allowed d (dividedDifference R i (X k) * p) := by
  by_cases hik : k = i
  · subst k
    rwa [dividedDifference_X, one_mul]
  by_cases hjk : k = i + 1
  · subst k
    rw [dividedDifference_X_next, neg_one_mul]
    exact hp.neg
  rw [dividedDifference_X_other _ _ hik hjk, zero_mul]
  exact zero _

/-- Multiplication by an individual variable increases a depth bound by one. -/
theorem X_mul (k : ℕ+) (hp : DivDepth allowed d p) :
    DivDepth allowed (d + 1) (X k * p) := by
  induction d generalizing p k with
  | zero => rw [show p = 0 from hp, mul_zero]; exact zero _
  | succ d ih =>
    intro i hi
    rw [dividedDifference_mul]
    apply (dd_X_mul k i hp).add
    simp only [variableSwap, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact ih _ (hp i hi)

/-- A swap at an allowed position preserves the depth bound. -/
theorem swap (i : ℕ+) (hi : allowed i) (hp : DivDepth allowed d p) :
    DivDepth allowed d (variableSwap R i (i + 1) p) := by
  cases d with
  | zero => rw [show p = 0 from hp, map_zero]; exact zero _
  | succ d =>
    have hroot := root_mul_variableDividedDifference
      ((show i < i + 1 from Nat.lt_succ_self (i : ℕ)).ne) p
    have hdiff : DivDepth allowed (d + 1) ((X i - X (i + 1)) * dividedDifference R i p) := by
      rw [sub_mul]
      exact ((hp i hi).X_mul i).sub ((hp i hi).X_mul (i + 1))
    have hswap : variableSwap R i (i + 1) p =
        p - (X i - X (i + 1)) * dividedDifference R i p := by
      rw [show (X i - X (i + 1)) * dividedDifference R i p =
        p - variableSwap R i (i + 1) p from hroot, sub_sub_cancel]
    rw [hswap]
    exact hp.sub hdiff

/-- The sum of the two bounds minus one is a depth bound for the product. -/
theorem mul {a b : ℕ} (hp : DivDepth allowed a p) (hq : DivDepth allowed b q) :
    DivDepth allowed (a + b - 1) (p * q) := by
  have h : ∀ s a b, a + b = s → ∀ p q : MvPolynomial ℕ+ R,
      DivDepth allowed a p → DivDepth allowed b q → DivDepth allowed (a + b - 1) (p * q) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hs p q hp hq
      cases a with
      | zero => rw [show p = 0 from hp, zero_mul]; exact zero _
      | succ a =>
        cases b with
        | zero => rw [show q = 0 from hq, mul_zero]; exact zero _
        | succ b =>
          rw [show a + 1 + (b + 1) - 1 = (a + b) + 1 by omega]
          intro i hi
          rw [dividedDifference_mul]
          have hl := ih (a + (b + 1)) (by omega) a (b + 1) rfl _ _ (hp i hi) hq
          have hr := ih ((a + 1) + b) (by omega) (a + 1) b rfl _ _ (hp.swap i hi) (hq i hi)
          rw [show a + (b + 1) - 1 = a + b by omega] at hl
          rw [show a + 1 + b - 1 = a + b by omega] at hr
          exact hl.add hr
  exact h _ a b rfl p q hp hq

/-- A word of the stated depth made of allowed letters annihilates the polynomial. -/
theorem word_eq_zero (hp : DivDepth allowed d p) (word : List ℕ+)
    (hlen : word.length = d) (hword : ∀ i ∈ word, allowed i) :
    wordDividedDifference R word p = 0 := by
  induction word using List.reverseRecOn generalizing d p with
  | nil => subst d; exact hp
  | append_singleton word i ih =>
    rw [List.length_append, List.length_singleton] at hlen
    subst d
    rw [wordDividedDifference_append, LinearMap.comp_apply]
    exact ih (hp i (hword i (by simp))) rfl fun j hj => hword j (List.mem_append_left _ hj)

end DivDepth

end Counting.RankExample
