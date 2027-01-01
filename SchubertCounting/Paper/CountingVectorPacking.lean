module

public import SchubertCounting.Paper.CountingVectorsRadix

/-!
# The packing of Corollary 6.13

For a positive integer `D` and a radix `β = 2T + 1`, the additive map
`λ(γ) = ∑_{j=1}^N D γ_j β^{N-j}` sends `D⁻¹ℤ^N` to `ℤ`. If `Dγ ∈ [-T, T]^N`, the integers
`Dγ_j + T` are the base-`β` digits of `λ(γ) + (β^N - 1)/2`. Hence `λ` preserves the
lexicographic order on this range, and `γ` is read back from these `N` digits.

* `pack`: the additive map `λ`.
* `pack_lt_pack_iff`: order preservation when the difference has digits in
  `[-T, T]`.
* `pack_eq_digitVal`, `shift_eq_digitVal`: `λ(γ) + (β^N - 1)/2` is read from the shifted digits.
* `unpack`, `unpack_pack`: decoding.
-/

@[expose] public section

namespace Counting.VectorValuation

variable {N : ℕ}

/-- **The packing of Corollary 6.13**: `λ(γ) = ∑_{j=1}^N D γ_j β^{N-j}`, the first coordinate most
significant. -/
def pack (N : ℕ) (D β : ℤ) : Lex (Fin N → ℚ) →+ ℚ where
  toFun γ := (D : ℚ) * radixRead β (ofLex γ)
  map_zero' := by simp
  map_add' x y := by
    change (D : ℚ) * radixRead β (ofLex x + ofLex y) = _
    rw [map_add, mul_add]

/-- The packing is `D` times the radix reading. -/
theorem pack_apply (D β : ℤ) (γ : Lex (Fin N → ℚ)) :
    pack N D β γ = (D : ℚ) * radixRead β (ofLex γ) := rfl

variable {D β T : ℤ}

/-- **Order preservation.** If `D(γ' - γ) ∈ [-T, T]^N` and `2T < β`, then `λ` compares `γ` and
`γ'` lexicographically. -/
theorem pack_lt_pack_iff (hD : 0 < D) (hT : 0 ≤ T) (hβ : 2 * T < β)
    {γ γ' : Lex (Fin N → ℚ)} (h : IntDigits D T (ofLex γ' - ofLex γ)) :
    pack N D β γ < pack N D β γ' ↔ γ < γ' := by
  rw [pack_apply, pack_apply, mul_lt_mul_iff_of_pos_left (by exact_mod_cast hD),
    radixRead_lt_iff hβ hT hD h]
  rfl

/-- If `Dγ = c` is integral, then `λ(γ)` is the integer with base-`β` digits `c`. -/
theorem pack_eq_digitVal (c : Fin N → ℤ) {γ : Lex (Fin N → ℚ)}
    (hγ : ∀ j, (D : ℚ) * ofLex γ j = c j) :
    pack N D β γ = (digitVal β (List.ofFn c) : ℚ) := by
  rw [pack_apply, radixRead_apply, Finset.mul_sum, digitVal_ofFn]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hγ j]
  ring

/-- The digits of `(β^N - 1)/2 = T(β^{N-1} + ⋯ + 1)` for `β = 2T + 1`. -/
theorem two_mul_digitVal_replicate (hβ : β = 2 * T + 1) :
    ∀ n : ℕ, 2 * digitVal β (List.replicate n T) = β ^ n - 1
  | 0 => by simp [digitVal]
  | n + 1 => by
    rw [List.replicate_succ, digitVal, List.length_replicate, mul_add,
      two_mul_digitVal_replicate hβ n, pow_succ]
    rw [hβ]
    ring

/-- The shift `(β^N - 1)/2` is the integer with all digits equal to `T`. -/
theorem shift_eq_digitVal (hβ : β = 2 * T + 1) (n : ℕ) :
    (β ^ n - 1) / 2 = digitVal β (List.replicate n T) := by
  rw [← two_mul_digitVal_replicate hβ n]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

/-- Adding the digit lists coordinatewise adds the integers. -/
theorem digitVal_ofFn_add (c d : Fin N → ℤ) :
    digitVal β (List.ofFn (c + d)) = digitVal β (List.ofFn c) + digitVal β (List.ofFn d) := by
  rw [digitVal_ofFn, digitVal_ofFn, digitVal_ofFn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

/-- The base-`β` digit of `x` at place `k`, counted from the least significant place. -/
def digitAt (β x : ℤ) (k : ℕ) : ℤ := x / β ^ k % β

/-- A list of digits in `[0, β)` gives an integer in `[0, β^length)`. -/
theorem digitVal_bounds (hβ : 0 < β) :
    ∀ ds : List ℤ, (∀ d ∈ ds, 0 ≤ d ∧ d < β) →
      0 ≤ digitVal β ds ∧ digitVal β ds < β ^ ds.length
  | [], _ => by simp [digitVal]
  | x :: xs, h => by
    obtain ⟨h0, h1⟩ := digitVal_bounds hβ xs fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
    have hp : 0 < β ^ xs.length := pow_pos hβ _
    rw [digitVal, List.length_cons, pow_succ]
    refine ⟨by positivity, ?_⟩
    nlinarith

/-- **Reading a digit.** The digit at place `length - 1 - i` of `digitVal β ds` is `ds[i]`. -/
theorem digitAt_digitVal (hβ : 0 < β) :
    ∀ (ds : List ℤ), (∀ d ∈ ds, 0 ≤ d ∧ d < β) → ∀ (i : ℕ) (hi : i < ds.length),
      digitAt β (digitVal β ds) (ds.length - 1 - i) = ds[i]
  | [], _, i, hi => by simp at hi
  | x :: xs, h, i, hi => by
    have hxs : ∀ d ∈ xs, 0 ≤ d ∧ d < β := fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
    obtain ⟨hr0, hr1⟩ := digitVal_bounds hβ xs hxs
    rw [digitVal, digitAt, List.length_cons]
    cases i with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      have hp : β ^ xs.length ≠ 0 := (pow_pos hβ _).ne'
      rw [add_comm, Int.add_mul_ediv_right _ _ hp, Int.ediv_eq_zero_of_lt hr0 hr1, zero_add,
        Int.emod_eq_of_lt hx0 hx1]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hk : xs.length + 1 - 1 - (i + 1) = xs.length - 1 - i := by omega
      rw [hk, List.getElem_cons_succ, ← digitAt_digitVal hβ xs hxs i hi', digitAt]
      set k := xs.length - 1 - i
      have hle : k + 1 ≤ xs.length := by omega
      have hsplit : β ^ xs.length = β ^ k * (β * β ^ (xs.length - (k + 1))) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hp : β ^ k ≠ 0 := (pow_pos hβ _).ne'
      rw [hsplit, show x * (β ^ k * (β * β ^ (xs.length - (k + 1)))) =
        (x * β ^ (xs.length - (k + 1))) * β * β ^ k by ring, add_comm,
        Int.add_mul_ediv_right _ _ hp, Int.add_mul_emod_self_right]

/-- **Decoding**: the `N` base-`β` digits of `o + (β^N - 1)/2`, minus `T`, divided by `D`. -/
def unpack (N : ℕ) (D β T : ℤ) (o : ℤ) : Lex (Fin N → ℚ) :=
  toLex fun j => ((digitAt β (o + (β ^ N - 1) / 2) (N - 1 - j.val) - T : ℤ) : ℚ) / D

/-- **Decoding recovers the vector.** If `Dγ ∈ [-T, T]^N` is integral and `β = 2T + 1`, then
`γ` is read back from the integer `λ(γ)`. -/
theorem unpack_pack (hD : 0 < D) (hT : 0 ≤ T) (hβ : β = 2 * T + 1) (c : Fin N → ℤ)
    (hc : ∀ j, |c j| ≤ T) {γ : Lex (Fin N → ℚ)} (hγ : ∀ j, (D : ℚ) * ofLex γ j = c j) (o : ℤ)
    (ho : (o : ℚ) = pack N D β γ) : unpack N D β T o = γ := by
  have hβ0 : 0 < β := by omega
  have ho' : o = digitVal β (List.ofFn c) := by
    exact_mod_cast ho.trans (pack_eq_digitVal c hγ)
  let d : Fin N → ℤ := c + fun _ => T
  have hshift : o + (β ^ N - 1) / 2 = digitVal β (List.ofFn d) := by
    rw [ho', shift_eq_digitVal hβ, ← List.ofFn_const, digitVal_ofFn_add]
  have hd : ∀ x ∈ List.ofFn d, 0 ≤ x ∧ x < β := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    have := abs_le.1 (hc j)
    simp only [d, Pi.add_apply]
    omega
  refine congrArg toLex (funext fun j => ?_)
  have hj : j.val < (List.ofFn d).length := by simp
  have hread := digitAt_digitVal hβ0 (List.ofFn d) hd j.val hj
  rw [List.length_ofFn, List.getElem_ofFn] at hread
  change ((digitAt β (o + (β ^ N - 1) / 2) (N - 1 - j.val) - T : ℤ) : ℚ) / D = ofLex γ j
  rw [hshift, hread]
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [div_eq_iff hD', mul_comm, hγ j]
  simp [d]

end Counting.VectorValuation
