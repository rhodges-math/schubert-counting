module

public import SchubertCounting.Paper.CountingRankRoundCycDiv
public import SchubertCounting.Paper.CountingRankSecondGalois
public import SchubertCounting.Paper.CountingRankSecondTens
public import SchubertCounting.Paper.CountingRankSecondCentral

/-!
# The substitution inside the cyclic algebra

Restore the indeterminate `z` in `Z`. Then every `Y_i` belongs to the cyclic algebra of the sums
`∑_{j<h} D(v_j) Z^j`, since the coefficients of the expansion belong to `K`. All entries of the
substitution are affine in `z`.

For a cyclic extension `L/K` with generator `σ` of order `h` and `c ∈ Lʰ`:

* `cycV1 c = ∑_j D(c_j) Z^j` at `z = 1`, with entries `σ^q(c_{p-q})`; `cycVz c` the same sum
  over `𝔻_L((z))`, with entries `σ^q(c_{p-q}) z^{[p<q]}`;
* `cycVz_mem`: `cycVz c` lies in the cyclic algebra for `ρ = σ^{-1}`;
* `scalD_mem`: the scalars `d ∈ 𝔻_K` lie in the cyclic algebra;
* `flatMat_cycBlocks`: the flattened matrix of blocks `∑_i C_i ⊗ cycVz(c_i)` is the affine matrix
  `M(V_low) + z M(V_up)`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] {r m : ℕ}
  (σ : L ≃ₐ[K] L)

/-- The algebra map into `𝔻_L` is the inclusion of constants. -/
theorem algebraMap_skewD (c : L) : algebraMap L (SkewD L r) c = constD L r c := rfl

variable (r) in
/-- `ρ = σ^{-1}` on the coefficients of `𝔻_L`. -/
noncomputable abbrev cycRho : SkewD L r →+* SkewD L r := galD σ⁻¹

/-- **`V₁(c) = ∑_j D(c_j) Z^j` at `z = 1`**: entries `σ^q(c_{p-q})`. -/
def cycV1 (c : Fin (m + 1) → L) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  fun p q => (σ ^ (q : ℕ)) (c (p - q))

/-- The part of `V(c)` below the wrap. -/
def cycVlow (c : Fin (m + 1) → L) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  fun p q => if p < q then 0 else (σ ^ (q : ℕ)) (c (p - q))

/-- The part of `V(c)` multiplied by `z`. -/
def cycVup (c : Fin (m + 1) → L) : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
  fun p q => if p < q then (σ ^ (q : ℕ)) (c (p - q)) else 0

/-- The lower and upper parts of `cycV1 c` add up to it. -/
theorem cycVlow_add_cycVup (c : Fin (m + 1) → L) : cycVlow σ c + cycVup σ c = cycV1 σ c := by
  ext p q
  simp only [cycVlow, cycVup, cycV1, Matrix.add_apply]
  split_ifs <;> simp

variable (r) in
/-- **`V(c) = ∑_j D(c_j) Z^j` over `𝔻_L((z))`**. -/
noncomputable def cycVz (c : Fin (m + 1) → L) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur (SkewD L r)) :=
  fun p q => MNSeries.C (constD L r ((σ ^ (q : ℕ)) (c (p - q)))) *
    (if p < q then piPow 1 else 1)

/-- A power of `z` chosen by a condition commutes with every series. -/
theorem ite_piPow_comm {D : Type*} [DivisionRing D] (b : Prop) [Decidable b] (x : Laur D) :
    (if b then piPow 1 else 1) * x = x * (if b then piPow 1 else 1) := by
  split_ifs
  · exact piPow_comm 1 x
  · rw [one_mul, mul_one]

/-- `ρ` on coefficients maps a constant series to the constant series of its image. -/
theorem cycMap_C {D : Type*} [DivisionRing D] (ρ : D →+* D) (x : D) :
    cycMap ρ (MNSeries.C x) = MNSeries.C (ρ x) :=
  laur_ext fun a => by
    change ρ (coeffL (MNSeries.C x) a) = _
    rw [coeffL_C, coeffL_C]
    split_ifs <;> simp

/-- `ρ` on coefficients fixes the powers of `z`. -/
theorem cycMap_piPow {D : Type*} [DivisionRing D] (ρ : D →+* D) (j : ℤ) :
    cycMap ρ (piPow j) = piPow j :=
  laur_ext fun a => by
    change ρ (coeffL (piPow j) a) = _
    rw [coeffL_piPow]
    split_ifs <;> simp

omit [Algebra K L] in
/-- The powers of `z` produced by `Z` on the two sides of an entry agree. -/
theorem cycZ_factor (p q : Fin (m + 1)) :
    ((if p = 0 then piPow 1 else 1) * (if p - 1 < q then piPow 1 else 1) : Laur (SkewD L r)) =
      (if p < q + 1 then piPow 1 else 1) * (if q = Fin.last m then piPow 1 else 1) := by
  have h1 : p - 1 < q ↔ p ≠ 0 ∧ (p : ℕ) ≤ q := by
    rw [Fin.lt_def, Fin.coe_sub_one]
    have := q.isLt
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
      omega
    · have hpv : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      omega
  have h2 : p < q + 1 ↔ q ≠ Fin.last m ∧ (p : ℕ) ≤ q := by
    rw [Fin.lt_def, Fin.val_add_one]
    by_cases hq : q = Fin.last m
    · simp only [hq, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
      omega
    · simp only [hq, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      omega
  simp only [h1, h2]
  by_cases hp : p = 0 <;> by_cases hq : q = Fin.last m
  · simp [hp, hq]
  · simp [hp, hq]
  · subst hq
    have : (p : ℕ) ≤ m := Nat.lt_succ_iff.mp p.isLt
    simp [hp, this]
  · by_cases hpq : (p : ℕ) ≤ q <;> simp [hp, hq, hpq]

/-- **`V(c)` lies in the cyclic algebra.** -/
theorem cycVz_mem (hσ : σ ^ (m + 1) = 1) (c : Fin (m + 1) → L) :
    cycVz r σ c ∈ cycS (cycRho r σ) := by
  show cycZ _ m * cycVz r σ c = (cycVz r σ c).map (cycMap _) * cycZ _ m
  ext p q
  rw [cycZ_mul_apply, mul_cycZ_apply, Matrix.map_apply]
  simp only [cycVz, map_mul, cycMap_C, apply_ite (cycMap _), cycMap_piPow, map_one, galD_constD]
  have hidx : p - (q + 1) = p - 1 - q := by rw [sub_add_eq_sub_sub, sub_right_comm]
  have hpow : σ⁻¹ * σ ^ ((q + 1 : Fin (m + 1)) : ℕ) = σ ^ (q : ℕ) := by
    rw [Fin.val_add_one]
    split_ifs with hq
    · rw [hq, Fin.val_last, pow_zero, mul_one]
      exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hσ])).symm
    · rw [pow_succ', inv_mul_cancel_left]
  rw [hidx, ← AlgEquiv.mul_apply, hpow, ← mul_assoc, ite_piPow_comm, mul_assoc, mul_assoc,
    cycZ_factor]

/-- The scalar matrix of `d ∈ 𝔻_K`. -/
noncomputable def scalD (d : SkewD K r) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur (SkewD L r)) :=
  Matrix.diagonal fun _ => MNSeries.C (extendD L r d)

/-- **Scalars from `𝔻_K` lie in the cyclic algebra.** -/
theorem scalD_mem (d : SkewD K r) : scalD (L := L) (m := m) d ∈ cycS (cycRho r σ) := by
  show cycZ _ m * scalD d = (scalD d).map (cycMap _) * cycZ _ m
  ext p q
  simp only [scalD, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_map (map_zero _), cycMap_C, galD_extendD]
  simp only [cycZ]
  split_ifs <;> simp [piPow_comm]

end Counting
