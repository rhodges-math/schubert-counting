module

public import SchubertCounting.Paper.CountingVectorPacking

/-!
# The packing preserves the lexicographic order on its range (Corollary 6.13)

If `Dγ, Dγ' ∈ [-T, T]^N` and `β = 2T + 1`, the shifted integers `λ(γ) + (β^N - 1)/2` and
`λ(γ') + (β^N - 1)/2` have the base-`β` digits `Dγ_j + T` and `Dγ'_j + T`. Hence `λ` compares `γ`
and `γ'` lexicographically. Here the digits of a difference lie in `[-(β - 1), β - 1]`.
-/

@[expose] public section

namespace Counting.VectorValuation

/-- With digits in `[-D, D]` and `D < R`, the later digits weigh less than one unit at the
leading digit. -/
theorem abs_digitVal_lt {R D : ℤ} (hR : D < R) (hD : 0 ≤ D) :
    ∀ xs : List ℤ, (∀ x ∈ xs, |x| ≤ D) → |digitVal R xs| < R ^ xs.length
  | [], _ => by simp [digitVal]
  | x :: xs, hx => by
    have ih := abs_digitVal_lt hR hD xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hxD := hx x List.mem_cons_self
    have hpos : 0 < R ^ xs.length := pow_pos (by linarith) _
    have h1 : |x * R ^ xs.length| ≤ D * R ^ xs.length := by
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hxD hpos.le
    have h2 := abs_add_le (x * R ^ xs.length) (digitVal R xs)
    have h3 : (D + 1) * R ^ xs.length ≤ R * R ^ xs.length :=
      mul_le_mul_of_nonneg_right (by omega) hpos.le
    simp only [digitVal, List.length_cons, pow_succ]
    nlinarith

/-- With digits in `[-D, D]` and `D < R`, the leading nonzero digit decides the sign. -/
theorem digitVal_pos_iff_of_lt {R D : ℤ} (hR : D < R) (hD : 0 ≤ D) :
    ∀ xs : List ℤ, (∀ x ∈ xs, |x| ≤ D) → (0 < digitVal R xs ↔ LexPos xs)
  | [], _ => by simp [digitVal, LexPos]
  | x :: xs, hx => by
    have hxs : ∀ y ∈ xs, |y| ≤ D := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have ih := digitVal_pos_iff_of_lt hR hD xs hxs
    have hb := abs_le.1 (abs_digitVal_lt hR hD xs hxs).le
    have hb' := abs_digitVal_lt hR hD xs hxs
    have hpos : 0 < R ^ xs.length := pow_pos (by linarith) _
    simp only [digitVal, LexPos]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · have : x * R ^ xs.length ≤ -R ^ xs.length := by nlinarith
      have hr : digitVal R xs < R ^ xs.length := lt_of_le_of_lt (le_abs_self _) hb'
      constructor
      · intro h
        exfalso
        linarith
      · rintro (h | ⟨h, _⟩) <;> omega
    · subst heq
      simp [ih]
    · have : R ^ xs.length ≤ x * R ^ xs.length := by nlinarith
      have hr : -R ^ xs.length < digitVal R xs := by
        have := neg_abs_le (digitVal R xs)
        linarith
      exact ⟨fun _ => Or.inl hgt, fun _ => by linarith⟩

variable {b : ℕ} {δ D R : ℤ} {u v : Fin b → ℚ}

/-- **The leading digit decides the sign** when the digits lie in `[-D, D]` with `D < R`. -/
theorem radixRead_pos_iff_of_lt (hR : D < R) (hD : 0 ≤ D) (hδ : 0 < δ)
    (h : IntDigits δ D v) : 0 < radixRead R v ↔ 0 < toLex v := by
  choose c hc hcD using h
  have hv : (δ : ℚ) • v = castVec c := funext fun t => by simp [castVec, hc t]
  have hδ' : (0 : ℚ) < δ := by exact_mod_cast hδ
  rw [← mul_pos_iff_of_pos_left hδ', ← smul_eq_mul, ← map_smul, hv, radixRead_digits,
    Int.cast_pos, digitVal_pos_iff_of_lt hR hD _ (fun x hx => ?_), lexPos_ofFn, ← hv,
    lex_pos_smul_iff hδ']
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
  exact hcD t

/-- **Comparisons are preserved** when the difference has digits in `[-D, D]` with `D < R`. -/
theorem radixRead_lt_iff_of_lt (hR : D < R) (hD : 0 ≤ D) (hδ : 0 < δ)
    (h : IntDigits δ D (v - u)) : radixRead R u < radixRead R v ↔ toLex u < toLex v := by
  rw [← sub_pos, ← map_sub, radixRead_pos_iff_of_lt hR hD hδ h, ← sub_pos (a := toLex v)]
  rfl

variable {N : ℕ} {T β : ℤ}

/-- **Order preservation on the range** of Corollary 6.13: if `Dγ, Dγ' ∈ [-T, T]^N` and
`β = 2T + 1`, then `λ(γ) < λ(γ')` exactly when `γ < γ'`. -/
theorem pack_lt_pack_iff_of_range (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    {γ γ' : Lex (Fin N → ℚ)} (h : IntDigits D T (ofLex γ)) (h' : IntDigits D T (ofLex γ')) :
    pack N D β γ < pack N D β γ' ↔ γ < γ' := by
  rw [pack_apply, pack_apply, mul_lt_mul_iff_of_pos_left (by exact_mod_cast hD),
    radixRead_lt_iff_of_lt (D := T + T) (by omega) (by omega) hD (h'.sub h)]
  rfl

/-- **Weak comparisons are preserved on the range** of Corollary 6.13. -/
theorem pack_le_pack_iff_of_range (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    {γ γ' : Lex (Fin N → ℚ)} (h : IntDigits D T (ofLex γ)) (h' : IntDigits D T (ofLex γ')) :
    pack N D β γ ≤ pack N D β γ' ↔ γ ≤ γ' := by
  rw [← not_lt, ← not_lt, pack_lt_pack_iff_of_range hD hT hβ h' h]
  exact Iff.rfl

/-- **Equalities are preserved on the range** of Corollary 6.13. -/
theorem pack_eq_pack_iff_of_range (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1)
    {γ γ' : Lex (Fin N → ℚ)} (h : IntDigits D T (ofLex γ)) (h' : IntDigits D T (ofLex γ')) :
    pack N D β γ = pack N D β γ' ↔ γ = γ' := by
  rw [le_antisymm_iff, le_antisymm_iff, pack_le_pack_iff_of_range hD hT hβ h h',
    pack_le_pack_iff_of_range hD hT hβ h' h]

end Counting.VectorValuation
