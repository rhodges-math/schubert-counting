module

public import SchubertCounting.Paper.CountingChartsInverseStep
public import SchubertCounting.Paper.CountingThirdFlag

/-!
# Removing the last insertion from a flag (recovery of the chart parameters)

The converse of the last-insertion step of the recovery of the chart parameters. A flag `X P_y E•`
of the lower orbit of `y`, whose row `m` vanishes in the columns before the block and has invertible
entries at the records of the block, is `X' P_{y'} L(q) E•` for the product `L(q)` of the factors of
Construction 2.22 of the descending block `s_{m-1} ⋯ s_{m-c}`, read by the backwards scan from `y`
to `y'`, with invertible parameters, and `X'` the identity beyond position `m - 1`; the upper
description passes to the shorter word (`exists_block_factor`). The letters are removed one at a
time from the right, clearing row `m` with the record columns.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- Products of upper unitriangular matrices are upper unitriangular. -/
theorem IsUpperUni.mul {b c : Matrix (Fin n) (Fin n) Q} (hb : IsUpperUni b)
    (hc : IsUpperUni c) : IsUpperUni (b * c) :=
  ⟨hb.1.mul hc.1, fun k => by rw [hb.1.mul_apply_self hc.1, hb.2, hc.2, one_mul]⟩

/-- A shear above the diagonal is upper unitriangular. -/
theorem isUpperUni_shear {i j : Fin n} (h : i < j) (x : Q) : IsUpperUni (shear i j x) :=
  ⟨(inUpperBorel_shear h x).1, fun k => by
    rw [shear, Matrix.add_apply, Matrix.one_apply_eq, single_apply,
      ite_eq_right (fun hk => h.ne (hk.1.trans hk.2.symm)), add_zero]⟩

/-- A shear with both positions at most `l` is the identity beyond `l`. -/
theorem fixesOutside_shear {l : ℕ} {i j : Fin n} (hi : i.val ≤ l) (hj : j.val ≤ l) (x : Q) :
    FixesOutside l (shear i j x) := fun r c h => by
  rw [shear, Matrix.add_apply, single_apply, ite_eq_right (fun h' => by
    rcases h with h | h <;> omega), add_zero]

/-- Products of matrices that are the identity beyond `l` are the identity beyond `l`. -/
theorem FixesOutside.mul {l : ℕ} {M N : Matrix (Fin n) (Fin n) Q} (hM : FixesOutside l M)
    (hN : FixesOutside l N) : FixesOutside l (M * N) := fun r c h => by
  rcases h with h | h
  · rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [hM r r (Or.inl h), Matrix.one_apply_eq, one_mul, hN r c (Or.inl h)]
    · intro k _ hk
      rw [hM r k (Or.inl h), Matrix.one_apply_ne hk.symm, zero_mul]
    · simp
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · rw [hN c c (Or.inr h), Matrix.one_apply_eq, mul_one, hM r c (Or.inr h)]
    · intro k _ hk
      rw [hN k c (Or.inr h), Matrix.one_apply_ne hk, mul_zero]
    · simp

/-- A permutation fixing the positions above `m` keeps the positions up to `m`. -/
theorem perm_val_le {m : ℕ} {y : Equiv.Perm (Fin n)} (hy : ∀ x : Fin n, m < x.val → y x = x)
    {t : Fin n} (ht : t.val ≤ m) : (y t).val ≤ m := by
  by_contra h
  have h' := hy (y t) (by omega)
  rw [y.injective h'] at h
  omega

/-- A lower unitriangular `X`, the identity beyond `m`, whose row `m` vanishes before `m`, is the
identity beyond `m - 1`. -/
theorem fixesOutside_pred {m : ℕ} (hm : m < n) {X : Matrix (Fin n) (Fin n) Q}
    (hX : IsLowerUni X) (hXm : FixesOutside m X)
    (hrow : ∀ k : Fin n, k.val < m → X ⟨m, hm⟩ k = 0) : FixesOutside (m - 1) X := by
  intro r c h
  by_cases hr : m < r.val
  · exact hXm r c (Or.inl hr)
  by_cases hc : m < c.val
  · exact hXm r c (Or.inr hc)
  rcases Nat.lt_or_ge (m - 1) r.val with h1 | h1
  · have hrm : r = ⟨m, hm⟩ := Fin.ext (by simp only; omega)
    subst hrm
    rcases Nat.lt_or_ge c.val m with h2 | h2
    · rw [hrow c h2, Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega))]
    · have hcm : c = ⟨m, hm⟩ := Fin.ext (by simp only; omega)
      rw [hcm, hX.2, Matrix.one_apply_eq]
  · rcases h with h | h
    · omega
    · rw [hX.1 r c (by rw [Fin.lt_def]; omega),
        Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]

/-- A descending block with one more letter, appended on the right. -/
theorem descBlock_eq_append (j : Fin n) (c : ℕ) (hc : c + 1 ≤ j.val) :
    descBlock j (c + 1) hc =
      descBlock j c (by omega) ++ [⟨j.val - 1 - c, by have := j.isLt; omega⟩] := by
  simp only [descBlock, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

/-- The product of the factors of Construction 2.22 depends only on the parameters at the omissions.
-/
theorem factorProd_congr_count (w : List (Fin (n - 1))) (ch : List Bool) {q q' : ℕ → Q}
    (hq : ∀ j, j < ch.count false → q j = q' j) : factorProd w ch q = factorProd w ch q' := by
  induction w generalizing ch q q' with
  | nil => rfl
  | cons i w ih =>
    cases ch with
    | nil => rfl
    | cons b ch =>
      cases b with
      | true =>
        simp only [factorProd]
        rw [ih ch fun j hj => hq j (by simpa using hj)]
      | false =>
        simp only [factorProd]
        rw [hq 0 (by simp), ih ch fun j hj => hq (j + 1) (by simp; omega)]

end Counting
