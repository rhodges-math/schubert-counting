module

public import SchubertCounting.SkewFields.Systems
public import Mathlib.Algebra.Polynomial.OfFn

/-! # Bounded-degree polynomial columns for right fractions

A quadratic matrix of size s gives fewer equations than unknowns when the column
has degree at most 2s − 2 and the denominator has degree at most 2s. Fullness of
the at an invertible specialization forces the denominator to be nonzero when evaluation
preserves nonzero bounded-degree column entries.
-/

@[expose] public section

namespace Counting

open Finset Matrix Polynomial SkewFields

variable {F E : Type*} [DivisionRing F] [DivisionRing E]

private abbrev FractionRows (s : ℕ) := Fin s × Fin (2 * s + 1)
private abbrev FractionCols (s : ℕ) := (Fin s × Fin (2 * s - 1)) ⊕ Fin (2 * s + 1)

private def fractionMatrix {s : ℕ} (M : Matrix (Fin s) (Fin s) F[X]) (v : Fin s → F) :
    Matrix (FractionRows s) (FractionCols s) F :=
  Matrix.of fun (i, q) c => match c with
    | .inl (j, k) => if k.val ≤ q.val then (M i j).coeff (q.val - k.val) else 0
    | .inr j => if j = q then -v i else 0

private noncomputable def fractionColumn {s : ℕ} (x : FractionCols s → F) (i : Fin s) : F[X] :=
  open Classical in Polynomial.ofFn (2 * s - 1) (fun k => x (.inl (i, k)))

private noncomputable def fractionDenom {s : ℕ} (x : FractionCols s → F) : F[X] :=
  open Classical in Polynomial.ofFn (2 * s + 1) (fun k => x (.inr k))

private theorem coeff_mul_ofFn [DecidableEq F] (p : F[X]) {m : ℕ} (x : Fin m → F) (q : ℕ) :
    (p * Polynomial.ofFn m x).coeff q =
      ∑ l : Fin m, if l.val ≤ q then p.coeff (q - l.val) * x l else 0 := by
  rw [Polynomial.ofFn_eq_sum_monomial, Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  split_ifs
  · rw [Polynomial.coeff_mul_C]
  · rfl

private theorem coeff_fraction_matrix {s : ℕ} (M : Matrix (Fin s) (Fin s) F[X])
    (v : Fin s → F) (x : FractionCols s → F) (i : Fin s) (q : Fin (2 * s + 1)) :
    ((M *ᵥ fractionColumn x) i - Polynomial.C (v i) * fractionDenom x).coeff q.val =
      (fractionMatrix M v *ᵥ x) (i, q) := by
  classical
  rw [Polynomial.coeff_sub, Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, fractionDenom, Polynomial.ofFn_coeff_eq_val_of_lt _ q.isLt]
  simp_rw [fractionColumn, coeff_mul_ofFn]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, fractionMatrix,
    ite_mul, sub_eq_add_neg]

private theorem fraction_kernel_nonzero {s : ℕ} (hs : 0 < s)
    (M : Matrix (Fin s) (Fin s) F[X]) (v : Fin s → F) :
    ∃ x : FractionCols s → F, fractionMatrix M v *ᵥ x = 0 ∧ x ≠ 0 := by
  let A := fractionMatrix M v
  have hRank : rightRank A ≤ Fintype.card (FractionRows s) :=
    (Submodule.finrank_le _).trans_eq finrank_columns
  have hsum := rightRank_add_rightNullity A
  have hcard : Fintype.card (FractionRows s) < Fintype.card (FractionCols s) := by
    simp only [FractionRows, FractionCols, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have hd : 2 * s + 1 = (2 * s - 1) + 2 := by omega
    conv_lhs => rw [hd, Nat.mul_add]
    omega
  have hn : 0 < rightNullity A := by omega
  let b := Module.finBasis Fᵐᵒᵖ (rightKer A)
  let x := b ⟨0, hn⟩
  exact ⟨x, x.property, fun h => b.ne_zero _ (Subtype.ext h)⟩

/-- The bounded coefficient system yields a solution with a nonzero right denominator. -/
theorem exists_right_fraction_column {s : ℕ} (hs : 0 < s)
    (M : Matrix (Fin s) (Fin s) F[X]) (v : Fin s → F) (hM : ∀ i j, (M i j).natDegree ≤ 2)
    (ev : F[X] →+* E) (he : ∀ p, p.natDegree ≤ 2 * s - 2 → ev p = 0 → p = 0)
    (hFull : IsUnit (M.map ev)) :
    ∃ (p : Fin s → F[X]) (b : F[X]), b ≠ 0 ∧ b.natDegree ≤ 2 * s ∧
      (∀ i, (p i).natDegree ≤ 2 * s - 2) ∧
      (∀ i, (M *ᵥ p) i = Polynomial.C (v i) * b) := by
  classical
  obtain ⟨x, hKernel, hx⟩ := fraction_kernel_nonzero hs M v
  let p := fractionColumn x
  let b := fractionDenom x
  have hbDeg : b.natDegree ≤ 2 * s :=
    Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) _)
  have hpDeg (i : Fin s) : (p i).natDegree ≤ 2 * s - 2 := by
    have h : (p i).natDegree < 2 * s - 1 := Polynomial.ofFn_natDegree_lt (by omega) _
    omega
  have heq (i : Fin s) : (M *ᵥ p) i = Polynomial.C (v i) * b := by
    apply sub_eq_zero.mp
    have hDeg : ((M *ᵥ p) i - Polynomial.C (v i) * b).natDegree ≤ 2 * s := by
      refine (Polynomial.natDegree_sub_le_of_le (m := 2 * s) (n := 2 * s) ?_ ?_).trans
        (max_self _).le
      · rw [Matrix.mulVec, dotProduct]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        have h := Polynomial.natDegree_mul_le_of_le (hM i j) (hpDeg j)
        exact h.trans (by omega)
      · have hc : (Polynomial.C (v i)).natDegree ≤ 0 := by simp
        simpa only [zero_add] using Polynomial.natDegree_mul_le_of_le hc hbDeg
    ext q
    by_cases hq : q < 2 * s + 1
    · exact (coeff_fraction_matrix M v x i ⟨q, hq⟩).trans
        (congrFun hKernel (i, ⟨q, hq⟩))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < q), Polynomial.coeff_zero]
  refine ⟨p, b, ?_, hbDeg, hpDeg, heq⟩
  intro hb
  have hImage : M.map ev *ᵥ (ev ∘ p) = 0 := by
    funext i
    rw [← RingHom.map_mulVec, heq i, hb, mul_zero, map_zero, Pi.zero_apply]
  have hpZero := (isUnit_iff_mulVec_eq_zero (M.map ev)).mp hFull _ hImage
  have hp0 (i : Fin s) : p i = 0 :=
    he _ (hpDeg i) (congrFun hpZero i)
  apply hx
  funext j
  cases j with
  | inl k =>
      have h := congrArg (fun r : F[X] => r.coeff k.2.val) (hp0 k.1)
      change (Polynomial.ofFn _ _).coeff k.2.val = (0 : F[X]).coeff k.2.val at h
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ k.2.isLt, Polynomial.coeff_zero] at h
      exact h
  | inr k =>
      have h := congrArg (fun r : F[X] => r.coeff k.val) hb
      change (Polynomial.ofFn _ _).coeff k.val = (0 : F[X]).coeff k.val at h
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ k.isLt, Polynomial.coeff_zero] at h
      exact h

end Counting
