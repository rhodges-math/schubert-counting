module

public import SchubertCounting.SkewFields.CanonicalComputeSpec
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-! # Sums, equality and the first term of represented functions

* Sums and differences: the direct sum of two representations
  (`SkewFields.sumStart`, `SkewFields.sumTrans`, `SkewFields.sumTerm`) represents the sum of the
  two functions (`SkewFields.eval_sumRep`); with the second terminal column negated, the
  difference. Its canonical form is computed by `SkewFields.canonForm`.
* Equality: a representation represents the zero function exactly when its start row vanishes on
  the computed basis of the suffix span (`SkewFields.zeroTest_eq_true_iff`); applied to the
  difference this decides equality (`SkewFields.eqTest_eq_true_iff`).
* The first term: in a full canonical representation the first state `j` with `βⱼ ≠ 0`
  (`SkewFields.firstTerm`) gives the least word, in the order, at which the function is nonzero,
  and the value there is `βⱼ` (`SkewFields.IsFullCanon.firstTerm_spec`). For the order `≺` on
  words in the free group this is the first term of the series, and its primary value is the least
  primary value of the support.

Cost: the direct sum has dimension `n₁ + n₂`; the zero test costs the suffix span
`O(|A| n⁴)` plus `n²` operations; the first term costs at most `n` comparisons with zero.
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix

variable {A K : Type*} [Field K] {n₁ n₂ : ℕ}

section Sum

/-- Start row of the direct sum. -/
def sumStart (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) : Fin (n₁ + n₂) → K :=
  Sum.elim α₁ α₂ ∘ finSumFinEquiv.symm

/-- Transitions of the direct sum. -/
def sumTrans (M₁ : A → Matrix (Fin n₁) (Fin n₁) K) (M₂ : A → Matrix (Fin n₂) (Fin n₂) K) :
    A → Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K :=
  fun ℓ => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (M₁ ℓ) 0 0 (M₂ ℓ))

/-- Terminal column of the direct sum. -/
def sumTerm (β₁ : Fin n₁ → K) (β₂ : Fin n₂ → K) : Fin (n₁ + n₂) → K :=
  Sum.elim β₁ β₂ ∘ finSumFinEquiv.symm

/-- Products of block diagonal matrices are block diagonal with the products of the blocks. -/
theorem prod_fromBlocks (M₁ : A → Matrix (Fin n₁) (Fin n₁) K)
    (M₂ : A → Matrix (Fin n₂) (Fin n₂) K) (w : List A) :
    (w.map fun ℓ => fromBlocks (M₁ ℓ) 0 0 (M₂ ℓ)).prod =
      fromBlocks (w.map M₁).prod 0 0 (w.map M₂).prod := by
  induction w with
  | nil => simp [fromBlocks_one]
  | cons ℓ w ih => simp [ih, fromBlocks_multiply]

/-- The direct sum represents the sum of the two functions. -/
theorem eval_sumRep (α₁ : Fin n₁ → K) (M₁ : A → Matrix (Fin n₁) (Fin n₁) K) (β₁ : Fin n₁ → K)
    (α₂ : Fin n₂ → K) (M₂ : A → Matrix (Fin n₂) (Fin n₂) K) (β₂ : Fin n₂ → K) (w : List A) :
    (sumStart α₁ α₂ ᵥ* (w.map (sumTrans M₁ M₂)).prod) ⬝ᵥ sumTerm β₁ β₂ =
      (α₁ ᵥ* (w.map M₁).prod) ⬝ᵥ β₁ + (α₂ ᵥ* (w.map M₂).prod) ⬝ᵥ β₂ := by
  have hprod : (w.map (sumTrans M₁ M₂)).prod =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (w.map M₁).prod 0 0 (w.map M₂).prod) := by
    rw [← prod_fromBlocks]
    have := map_list_prod (reindexAlgEquiv K K (finSumFinEquiv (m := n₁) (n := n₂)))
      (w.map fun ℓ => fromBlocks (M₁ ℓ) 0 0 (M₂ ℓ))
    rw [coe_reindexAlgEquiv] at this
    rw [this, List.map_map]
    rfl
  rw [hprod, reindex_apply, sumStart, sumTerm, submatrix_vecMul_equiv,
    comp_equiv_symm_dotProduct]
  simp only [Equiv.symm_symm, Function.comp_assoc]
  rw [vecMul_fromBlocks]
  simp [sumElim_dotProduct_sumElim]

end Sum

section Zero

variable [DecidableEq K] {n : ℕ}

/-- The zero test: the start row vanishes on the computed basis of the suffix span. -/
def zeroTest (letters : List A) (α : Fin n → K) (M : A → Matrix (Fin n) (Fin n) K)
    (β : Fin n → K) : Bool :=
  decide (∀ k, α ⬝ᵥ suffixBasis letters M β k = 0)

/-- The zero test succeeds exactly when the represented function vanishes on every word. -/
theorem zeroTest_eq_true_iff {letters : List A} (hl : ∀ ℓ, ℓ ∈ letters) (α : Fin n → K)
    (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    zeroTest letters α M β = true ↔ ∀ w : List A, (α ᵥ* (w.map M).prod) ⬝ᵥ β = 0 := by
  rw [zeroTest, decide_eq_true_iff]
  have hsp := span_suffixBasis (K := K) hl (M := M) (β := β)
  constructor
  · intro h w
    rw [← dotProduct_mulVec]
    refine dotProduct_eq_zero_span (S := Set.range (suffixBasis letters M β)) ?_ _ ?_
    · rintro _ ⟨k, rfl⟩; exact h k
    · rw [hsp]; exact subset_span ⟨w, rfl⟩
  · intro h k
    have hk : suffixBasis letters M β k ∈ suffixSpace M β := hsp ▸ subset_span ⟨k, rfl⟩
    refine dotProduct_eq_zero_of_suffix (fun s => ?_) hk
    rw [dotProduct_mulVec]; exact h s

/-- The equality test: the zero test of the difference. -/
def eqTest (letters : List A) (α₁ : Fin n₁ → K) (M₁ : A → Matrix (Fin n₁) (Fin n₁) K)
    (β₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) (M₂ : A → Matrix (Fin n₂) (Fin n₂) K)
    (β₂ : Fin n₂ → K) : Bool :=
  zeroTest letters (sumStart α₁ α₂) (sumTrans M₁ M₂) (sumTerm β₁ (-β₂))

/-- The equality test succeeds exactly when the two represented functions agree on every word. -/
theorem eqTest_eq_true_iff {letters : List A} (hl : ∀ ℓ, ℓ ∈ letters) (α₁ : Fin n₁ → K)
    (M₁ : A → Matrix (Fin n₁) (Fin n₁) K) (β₁ : Fin n₁ → K) (α₂ : Fin n₂ → K)
    (M₂ : A → Matrix (Fin n₂) (Fin n₂) K) (β₂ : Fin n₂ → K) :
    eqTest letters α₁ M₁ β₁ α₂ M₂ β₂ = true ↔
      ∀ w : List A, (α₁ ᵥ* (w.map M₁).prod) ⬝ᵥ β₁ = (α₂ ᵥ* (w.map M₂).prod) ⬝ᵥ β₂ := by
  rw [eqTest, zeroTest_eq_true_iff hl]
  refine forall_congr' fun w => ?_
  rw [eval_sumRep, dotProduct_neg, ← sub_eq_add_neg, sub_eq_zero]

end Zero

section First

variable [DecidableEq K] {n : ℕ}

/-- The first state with a nonzero terminal entry. -/
def firstTerm (β : Fin n → K) : Option (Fin n) :=
  if h : ∃ j, β j ≠ 0 then some (Fin.find (fun j => β j ≠ 0) h) else none

variable {f : List A → K} {r : List A → List A → Prop} {p : Fin n → List A} {α : Fin n → K}
  {M : A → Matrix (Fin n) (Fin n) K} {β : Fin n → K}

omit [DecidableEq K] in
/-- The state order along any word: `(α M_w)ᵢ ≠ 0 ⇒ pᵢ ≼ w`. -/
theorem IsFullCanon.row_ne_zero [IsStrictTotalOrder (List A) r] (h : IsFullCanon f r p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q) (w : List A) {i : Fin n}
    (hi : (α ᵥ* (w.map M).prod) i ≠ 0) : p i = w ∨ r (p i) w := by
  classical
  have hspan := deriv_mem_span_canonSet hwf w
  rw [h.span_le_eq] at hspan
  exact h.coord_support (fun i => p i = w ∨ r (p i) w) (x := fun s => f (w ++ s))
    (fun s => h.deriv_eq w s) hspan i hi

/-- The first term: the first state with `βⱼ ≠ 0` is the least word at which `f` is
nonzero, and the value there is `βⱼ`. -/
theorem IsFullCanon.firstTerm_spec [IsStrictTotalOrder (List A) r] (h : IsFullCanon f r p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q) {j : Fin n}
    (hj : firstTerm β = some j) :
    f (p j) = β j ∧ β j ≠ 0 ∧ ∀ w, f w ≠ 0 → p j = w ∨ r (p j) w := by
  unfold firstTerm at hj
  split_ifs at hj with hex
  cases hj
  refine ⟨(h.term _).symm, Fin.find_spec (p := fun j => β j ≠ 0) hex, fun w hw => ?_⟩
  rw [h.eval, dotProduct] at hw
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [mul_ne_zero_iff] at hi
  have hle : ¬ i < Fin.find (fun j => β j ≠ 0) hex := fun hlt =>
    Fin.find_min (p := fun j => β j ≠ 0) hex hlt hi.2
  have hpi := h.row_ne_zero hwf w hi.1
  rcases eq_or_lt_of_le (not_lt.1 hle) with he | hlt
  · rw [he]; exact hpi
  · have := h.lt _ _ hlt
    rcases hpi with e | e
    · exact Or.inr (e ▸ this)
    · exact Or.inr (_root_.trans this e)

/-- With no nonzero terminal entry the function vanishes. -/
theorem IsFullCanon.eq_zero_of_firstTerm (h : IsFullCanon f r p α M β)
    (hj : firstTerm β = none) (w : List A) : f w = 0 := by
  unfold firstTerm at hj
  split_ifs at hj with hex
  push Not at hex
  rw [h.eval, dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [hex i, mul_zero]

end First

end SkewFields
