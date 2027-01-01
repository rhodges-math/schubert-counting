module

public import SchubertCounting.Paper.CountingDeodharWordReadPolynomials

/-! # Rank-one correctness of the denominator-free readback step -/

@[expose] public section

namespace Counting

open Matrix

noncomputable section

variable {n : ℕ} {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin n) (Fin n)

private theorem letterLeft_lt_right (i : Fin (n - 1)) : letterLeft i < letterRight i := by
  simp [letterLeft, letterRight, Fin.lt_def]

/-- The coefficient of the upper shear in the head of a Bruhat cell word. -/
def deodharWordHead (i : Fin (n - 1)) (A : Mat K) : K :=
  A (letterLeft i) (letterRight i) * (A (letterRight i) (letterRight i))⁻¹

private theorem deodharWordHead_decomposition (i : Fin (n - 1)) {A : Mat K} (hA : InUpperBorel A) :
    ∃ B : Mat K, InUpperBorel B ∧ A * permBlock (adjSwap i) =
      shear (letterLeft i) (letterRight i) (deodharWordHead i A) * permBlock (adjSwap i) * B := by
  let L := letterLeft i
  let R := letterRight i
  let t := deodharWordHead i A
  let P : Mat K := permBlock (adjSwap i)
  let C := shear L R (-t) * A
  have hP : P * P = 1 := permBlock_adjSwap_mul_self i
  have hC : InUpperBorel C := (inUpperBorel_shear (letterLeft_lt_right i) _).mul hA
  have hZero : C L R = 0 := by
    simp only [C, shear_mul_apply, ite_true, t, deodharWordHead, L, R]
    rw [neg_mul, mul_assoc, inv_mul_cancel₀ (hA.2 _).ne_zero, mul_one, add_neg_cancel]
  have hB : InUpperBorel (P * C * P) := inUpperBorel_conj_adjSwap i hC hZero
  refine ⟨P * C * P, hB, ?_⟩
  change A * P = shear L R t * P * (P * C * P)
  calc
    _ = (shear L R t * shear L R (-t)) * A * P := by
      rw [shear_mul_shear (letterLeft_ne_letterRight i), add_neg_cancel, shear_zero, Matrix.one_mul]
    _ = shear L R t * (P * P) * C * P := by
      rw [hP, Matrix.mul_one]
      change (shear L R t * shear L R (-t)) * A * P = shear L R t * (shear L R (-t) * A) * P
      rw [Matrix.mul_assoc (shear L R t)]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem omittedUpperFactor (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    ∃ C : Mat K, InUpperBorel C ∧ shear (letterRight i) (letterLeft i) q =
      shear (letterLeft i) (letterRight i) q⁻¹ * permBlock (adjSwap i) * C := by
  obtain ⟨B, hB, h⟩ := shear_perm_eq_lower_upper i (inv_ne_zero hq)
  rw [inv_inv] at h
  obtain ⟨C, hC, -, hBC⟩ := hB.exists_inv
  exact ⟨C, hC, by rw [h, Matrix.mul_assoc, hBC, Matrix.mul_one]⟩

/-- Read the exact upper shear coefficient from a head factor of the given flag. -/
theorem deodharWordHead_eq_of_factor (i : Fin (n - 1)) {τ : Equiv.Perm (Fin n)}
    (hAsc : τ.symm (letterLeft i) < τ.symm (letterRight i)) {A Y b : Mat K}
    (hA : InUpperBorel A) (hY : InUpperOrbit τ Y) (hb : InUpperBorel b)
    (keep : Bool) (q : K) (hq : keep = false → q ≠ 0)
    (h : A * permBlock (adjSwap i * τ) = factor i keep q * Y * b) :
    deodharWordHead i A = if keep then 0 else q⁻¹ := by
  obtain ⟨B, hB, hHead⟩ := deodharWordHead_decomposition i hA
  have hUpper : InUpperOrbit τ (B * permBlock τ) :=
    ⟨B, 1, hB, inUpperBorel_one, by rw [Matrix.mul_one]⟩
  have hEq : shear (letterLeft i) (letterRight i) (deodharWordHead i A) *
      permBlock (adjSwap i) * (B * permBlock τ) = factor i keep q * (Y * b) := by
    rw [← Matrix.mul_assoc, ← hHead, Matrix.mul_assoc A, permBlock_mul, h, Matrix.mul_assoc]
  cases keep with
  | true =>
    refine firstShearParameter_eq i hAsc hUpper (hY.mul_upper hb) inUpperBorel_one ?_
    simpa [factor, shear_zero] using hEq
  | false =>
    obtain ⟨C, hC, hO⟩ := omittedUpperFactor i (hq rfl)
    refine firstShearParameter_eq i hAsc hUpper ((hY.mul_upper hb).upper_mul_left hC)
      inUpperBorel_one ?_
    simpa [factor, Matrix.mul_assoc, hO] using hEq

/-- A selected step with zero upper head remains in the ordinary upper cell of the suffix. -/
theorem deodharStripSelected_inUpperBorel (i : Fin (n - 1)) {A : Mat K} (hA : InUpperBorel A)
    (hHead : deodharWordHead i A = 0) :
    InUpperBorel (deodharStripSelected i A) := by
  have h := (mul_eq_zero.mp hHead).resolve_right (inv_ne_zero (hA.2 _).ne_zero)
  exact inUpperBorel_conj_adjSwap i hA h

/-- The selected polynomial strip removes the head permutation from the frame. -/
theorem deodharStripSelected_mul_perm (i : Fin (n - 1)) (τ : Equiv.Perm (Fin n)) (A : Mat K) :
    deodharStripSelected i A * permBlock τ = permBlock (adjSwap i) *
        (A * permBlock (adjSwap i * τ)) := by
  simp only [deodharStripSelected, ← permBlock_mul, Matrix.mul_assoc]

/-- The omitted polynomial strip is a nonzero scalar times the frame with the head shear removed. -/
theorem deodharStripOmitted_eq (i : Fin (n - 1)) {A : Mat K} {q : K}
    (hA : InUpperBorel A) (hq : q ≠ 0) (hHead : deodharWordHead i A = q⁻¹) :
    let u := A (letterLeft i) (letterRight i)
    let v := A (letterRight i) (letterRight i)
    u ≠ 0 ∧ v ≠ 0 ∧ u⁻¹ * v = q ∧
      deodharStripOmitted i A =
        u • (shear (letterRight i) (letterLeft i) (-q) * (A * permBlock (adjSwap i))) := by
  let L := letterLeft i
  let R := letterRight i
  let u := A L R
  let v := A R R
  have hv : v ≠ 0 := (hA.2 R).ne_zero
  change u * v⁻¹ = q⁻¹ at hHead
  have hInv : v * u⁻¹ = q := by
    calc
      _ = (u * v⁻¹)⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
      _ = q := by rw [hHead, inv_inv]
  have hu : u ≠ 0 := by
    intro he
    exact (inv_ne_zero hq) (by simpa [he] using hHead.symm)
  have hCoef : u * -q = -v := by
    rw [mul_neg, ← hInv, mul_left_comm, mul_inv_cancel₀ hu, mul_one]
  have hS : u • (shear R L (-q) : Mat K) = u • 1 - single R L v := by
    rw [shear, smul_add, smul_single, smul_eq_mul, hCoef, ← single_neg, sub_eq_add_neg]
  refine ⟨hu, hv, (mul_comm _ _).trans hInv, ?_⟩
  change (u • A - single R L v * A) * permBlock (adjSwap i) =
    u • (shear R L (-q) * (A * permBlock (adjSwap i)))
  rw [← smul_mul_assoc, hS]
  simp only [sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc]

/-- The omitted polynomial strip remains upper triangular with unit diagonal. -/
theorem deodharStripOmitted_inUpperBorel (i : Fin (n - 1)) {A : Mat K} {q : K}
    (hA : InUpperBorel A) (hq : q ≠ 0) (hHead : deodharWordHead i A = q⁻¹) :
    InUpperBorel (deodharStripOmitted i A) := by
  obtain ⟨hu, _, _, hStrip⟩ := deodharStripOmitted_eq i hA hq hHead
  obtain ⟨B, hB, hHeadEq⟩ := deodharWordHead_decomposition i hA
  obtain ⟨D, hD, hD_eq⟩ := shear_perm_eq_lower_upper i (inv_ne_zero hq)
  rw [inv_inv] at hD_eq
  have hSplit :
      shear (letterRight i) (letterLeft i) (-q) * (A * permBlock (adjSwap i)) = D * B := by
    rw [hHeadEq, hHead, hD_eq, ← Matrix.mul_assoc _ _ B, ← Matrix.mul_assoc _ _ D,
      shear_mul_shear (letterLeft_ne_letterRight i).symm, neg_add_cancel, shear_zero,
          Matrix.one_mul]
  rw [hStrip, hSplit]
  exact ⟨fun r c hrc => by rw [Matrix.smul_apply, (hD.mul hB).1 r c hrc, smul_zero],
    fun j => hu.isUnit.mul ((hD.mul hB).2 j)⟩

end

end Counting
