module

public import SchubertCounting.Paper.CountingLatticeCost
public import SchubertCounting.Paper.CountingVectorsReps
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Reading value vectors in a radix

The radix reading takes a vector `(v_1, …, v_N)` of `ℚ^N` to the number `∑_t v_t R^{N-t}` (first
coordinate most significant; `radixRead R`, a linear map). If `δ v` has integer coordinates of
absolute value at most `D` with `2D < R` (`IntDigits δ D v`), the first nonzero coordinate
determines the sign (`radixRead_pos_iff`, `radixRead_eq_zero_iff`): this is the leading
digit argument (`digitVal_pos_iff`) after multiplication by `δ`. Hence comparisons of vectors whose
difference has such digits are preserved (`radixRead_lt_iff`, `radixRead_le_iff`,
`radixRead_eq_iff`).
-/

@[expose] public section

namespace Counting

variable {b : ℕ}

/-- Lexicographic positivity: the first nonzero coordinate is positive. -/
theorem lex_pos_iff' (v : Fin b → ℚ) : 0 < toLex v ↔ ∃ i, (∀ j < i, v j = 0) ∧ 0 < v i := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    exact ⟨i, fun j hj => (hi j hj).symm, hlt⟩
  · rintro ⟨i, hi, hlt⟩
    exact ⟨i, fun j hj => (hi j hj).symm, hlt⟩

/-- `digitVal` of the list of coordinates is `∑_t c_t R^{N-1-t}`. -/
theorem digitVal_ofFn (R : ℤ) : ∀ {b : ℕ} (c : Fin b → ℤ),
    digitVal R (List.ofFn c) = ∑ t, c t * R ^ (b - 1 - t.val)
  | 0, c => by simp [digitVal]
  | b + 1, c => by
    rw [List.ofFn_succ, digitVal, digitVal_ofFn R, Fin.sum_univ_succ, List.length_ofFn]
    simp only [Fin.val_zero, Fin.val_succ]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun t _ => ?_)
    congr 2
    omega

/-- `LexPos` of the list of coordinates is lexicographic positivity. -/
theorem lexPos_ofFn : ∀ {b : ℕ} (c : Fin b → ℤ),
    LexPos (List.ofFn c) ↔ 0 < toLex (castVec c)
  | 0, c => by
    simp only [List.ofFn_zero, LexPos, false_iff, lex_pos_iff']
    rintro ⟨i, -⟩
    exact i.elim0
  | b + 1, c => by
    rw [List.ofFn_succ, LexPos, lexPos_ofFn, lex_pos_iff', lex_pos_iff']
    simp only [castVec, Int.cast_pos, Int.cast_eq_zero]
    constructor
    · rintro (h | ⟨h0, i, hi, hlt⟩)
      · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
      · refine ⟨i.succ, fun j hj => ?_, hlt⟩
        cases j using Fin.cases with
        | zero => exact h0
        | succ j => exact hi j (Fin.succ_lt_succ_iff.1 hj)
    · rintro ⟨i, hi, hlt⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hlt
      | succ i =>
        exact Or.inr ⟨hi 0 (Fin.succ_pos i), i, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.2 hj),
          hlt⟩

/-- **Reading in radix `R`**: `v ↦ ∑_t v_t R^{N-1-t}`, the first coordinate most significant. -/
def radixRead (R : ℤ) : (Fin b → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ t, v t * (R : ℚ) ^ (b - 1 - t.val)
  map_add' u v := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The reading as a sum. -/
theorem radixRead_apply (R : ℤ) (v : Fin b → ℚ) :
    radixRead R v = ∑ t, v t * (R : ℚ) ^ (b - 1 - t.val) := rfl

/-- `δ v` has integer coordinates of absolute value at most `D`. -/
def IntDigits (δ D : ℤ) (v : Fin b → ℚ) : Prop := ∀ t, ∃ c : ℤ, δ * v t = c ∧ |c| ≤ D

variable {δ D D' : ℤ} {u v : Fin b → ℚ}

/-- Larger digit bounds. -/
theorem IntDigits.mono (h : IntDigits δ D v) (hD : D ≤ D') : IntDigits δ D' v := fun t => by
  obtain ⟨c, hc, hcD⟩ := h t
  exact ⟨c, hc, hcD.trans hD⟩

/-- Digits of a sum. -/
theorem IntDigits.add (hu : IntDigits δ D u) (hv : IntDigits δ D' v) :
    IntDigits δ (D + D') (u + v) := fun t => by
  obtain ⟨c, hc, hcD⟩ := hu t
  obtain ⟨c', hc', hcD'⟩ := hv t
  refine ⟨c + c', ?_, (abs_add_le c c').trans (add_le_add hcD hcD')⟩
  simp only [Pi.add_apply, mul_add, hc, hc', Int.cast_add]

/-- Digits of an integer multiple. -/
theorem IntDigits.zsmul (k : ℤ) (h : IntDigits δ D v) :
    IntDigits δ (|k| * D) ((k : ℚ) • v) := fun t => by
  obtain ⟨c, hc, hcD⟩ := h t
  refine ⟨k * c, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← hc]
    ring
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hcD (abs_nonneg k)

/-- Digits of the negative. -/
theorem IntDigits.neg (h : IntDigits δ D v) : IntDigits δ D (-v) := by
  have := h.zsmul (-1)
  simpa using this

/-- Digits of a difference. -/
theorem IntDigits.sub (hu : IntDigits δ D u) (hv : IntDigits δ D' v) :
    IntDigits δ (D + D') (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- The zero vector. -/
theorem intDigits_zero (δ : ℤ) : IntDigits δ 0 (0 : Fin b → ℚ) := fun _ => ⟨0, by simp, by simp⟩

/-- Digits of a finite sum. -/
theorem intDigits_sum {ι : Type*} (s : Finset ι) (f : ι → Fin b → ℚ) (E : ι → ℤ)
    (h : ∀ i ∈ s, IntDigits δ (E i) (f i)) : IntDigits δ (∑ i ∈ s, E i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intDigits_zero δ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Positive multiples keep lexicographic positivity. -/
theorem lex_pos_smul_iff {c : ℚ} (hc : 0 < c) (v : Fin b → ℚ) :
    0 < toLex (c • v) ↔ 0 < toLex v := by
  rw [lex_pos_iff', lex_pos_iff']
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
  exact exists_congr fun i => and_congr Iff.rfl (mul_pos_iff_of_pos_left hc)

/-- The reading of `δ v` is the integer read from its digits. -/
theorem radixRead_digits (R : ℤ) (c : Fin b → ℤ) :
    radixRead R (castVec c) = (digitVal R (List.ofFn c) : ℚ) := by
  rw [radixRead_apply, digitVal_ofFn]
  push_cast
  rfl

variable {R : ℤ}

/-- **The leading digit decides the sign.** -/
theorem radixRead_pos_iff (hR : 2 * D < R) (hD : 0 ≤ D) (hδ : 0 < δ) (h : IntDigits δ D v) :
    0 < radixRead R v ↔ 0 < toLex v := by
  choose c hc hcD using h
  have hv : (δ : ℚ) • v = castVec c := funext fun t => by simp [castVec, hc t]
  have hδ' : (0 : ℚ) < δ := by exact_mod_cast hδ
  rw [← mul_pos_iff_of_pos_left hδ', ← smul_eq_mul, ← map_smul, hv, radixRead_digits,
    Int.cast_pos, digitVal_pos_iff hR hD _ (fun x hx => ?_), lexPos_ofFn, ← hv,
    lex_pos_smul_iff hδ']
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
  exact hcD t

/-- **The reading vanishes only at zero.** -/
theorem radixRead_eq_zero_iff (hR : 2 * D < R) (hD : 0 ≤ D) (hδ : 0 < δ)
    (h : IntDigits δ D v) : radixRead R v = 0 ↔ v = 0 := by
  choose c hc hcD using h
  have hv : (δ : ℚ) • v = castVec c := funext fun t => by simp [castVec, hc t]
  have hδ' : (0 : ℚ) < δ := by exact_mod_cast hδ
  rw [← mul_eq_zero_iff_left hδ'.ne', ← smul_eq_mul, ← map_smul, hv, radixRead_digits,
    Int.cast_eq_zero, digitVal_eq_zero_iff hR hD _ (fun x hx => ?_)]
  · constructor
    · intro h0
      have : castVec c = 0 := funext fun t => by
        simp [castVec, h0 (c t) (List.mem_ofFn.2 ⟨t, rfl⟩)]
      rw [← hv] at this
      exact (smul_eq_zero.1 this).resolve_left hδ'.ne'
    · rintro rfl x hx
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
      have := congrFun hv t
      simp only [smul_zero, Pi.zero_apply, castVec] at this
      exact_mod_cast this.symm
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    exact hcD t

/-- **Comparisons are preserved** when the difference has small digits. -/
theorem radixRead_lt_iff (hR : 2 * D < R) (hD : 0 ≤ D) (hδ : 0 < δ) (h : IntDigits δ D (v - u)) :
    radixRead R u < radixRead R v ↔ toLex u < toLex v := by
  rw [← sub_pos, ← map_sub, radixRead_pos_iff hR hD hδ h, ← sub_pos (a := toLex v)]
  rfl

/-- **Equalities are preserved** when the difference has small digits. -/
theorem radixRead_eq_iff (hR : 2 * D < R) (hD : 0 ≤ D) (hδ : 0 < δ) (h : IntDigits δ D (v - u)) :
    radixRead R u = radixRead R v ↔ u = v := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, radixRead_eq_zero_iff hR hD hδ h, sub_eq_zero,
    eq_comm]

/-- **Weak comparisons are preserved** when the difference has small digits. -/
theorem radixRead_le_iff (hR : 2 * D < R) (hD : 0 ≤ D) (hδ : 0 < δ) (h : IntDigits δ D (v - u)) :
    radixRead R u ≤ radixRead R v ↔ toLex u ≤ toLex v := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, radixRead_lt_iff hR hD hδ h, radixRead_eq_iff hR hD hδ h]
  exact or_congr Iff.rfl toLex_inj.symm

end Counting
