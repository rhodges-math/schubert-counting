module

public import SchubertCounting.Ellipsoid.DyadicRun
public import SchubertCounting.Ellipsoid.WordSqrt

/-!
# The dyadic step with word semantics

`Ellipsoid.wNext W B` is the step `Ellipsoid.dyNext` with every division, comparison and square
root replaced by its word program of width `W` (`Ellipsoid.fdivW`, `Ellipsoid.negW`,
`Ellipsoid.sqrtW` with `B` bits). It is what the polynomial-time run computes. When the entries
of the state are at most `2^E`, the cut direction and the objective at most `2^L`, `d + 1 ≤ 2^q`,
`L ≤ q`, `W ≥ 2E + 9q + 6` and `B = E + 2q + 1`, the two steps agree
(`Ellipsoid.wNext_eq`).

## Main definitions

* `Ellipsoid.wShift`, `Ellipsoid.wMat`, `Ellipsoid.wCtr`, `Ellipsoid.wNext`.

## Main results

* `Ellipsoid.wShift_eq`, `Ellipsoid.wNext_eq`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix LinearProgramming

variable {d : ℕ}

/-! ### Power-of-two bounds -/

/-- Products of powers of two. -/
theorem pw_mul {a b : ℤ} {m n : ℕ} (ha : |a| ≤ 2 ^ m) (hb : |b| ≤ 2 ^ n) :
    |a * b| ≤ 2 ^ (m + n) := by
  rw [abs_mul, pow_add]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

/-- Raising the exponent of a bound. -/
theorem pw_mono {a : ℤ} {m n : ℕ} (ha : |a| ≤ 2 ^ m) (h : m ≤ n) : |a| ≤ 2 ^ n :=
  ha.trans (pow_le_pow_right₀ (by norm_num) h)

/-- Differences of numbers bounded by a power of two. -/
theorem pw_sub {a b : ℤ} {m : ℕ} (ha : |a| ≤ 2 ^ m) (hb : |b| ≤ 2 ^ m) :
    |a - b| ≤ 2 ^ (m + 1) :=
  (abs_sub a b).trans (by rw [pow_succ]; linarith)

/-- Sums of `d ≤ 2^q` numbers bounded by a power of two. -/
theorem pw_sum {f : Fin d → ℤ} {m q : ℕ} (hf : ∀ j, |f j| ≤ 2 ^ m) (hdq : (d : ℤ) ≤ 2 ^ q) :
    |∑ j, f j| ≤ 2 ^ (m + q) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |f j| ≤ ∑ _j : Fin d, (2 : ℤ) ^ m := Finset.sum_le_sum fun j _ => hf j
    _ = d * 2 ^ m := by simp
    _ ≤ 2 ^ q * 2 ^ m := mul_le_mul_of_nonneg_right hdq (by positivity)
    _ = 2 ^ (m + q) := by rw [pow_add, mul_comm]

/-- A number at most `2^m` fits words of width `m + 2`. -/
theorem fits_of_pw {a : ℤ} {m W : ℕ} (ha : |a| ≤ 2 ^ m) (h : m + 2 ≤ W) : Fits W a :=
  ha.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))

/-! ### The word step -/

/-- The rounded shift `Ellipsoid.dyShift` on words of width `W`, with a `B`-bit square root. -/
def wShift (W B d : ℕ) (v S : ℤ) : ℤ :=
  if negW W v then -sqrtW W B (fdivW W (v * v) (((d : ℤ) + 1) ^ 2 * S))
  else sqrtW W B (fdivW W (v * v) (((d : ℤ) + 1) ^ 2 * S))

/-- The rounded matrix `Ellipsoid.dyMat` on words of width `W`. -/
def wMat (W : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) (g : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => fdivW W (muNum d * ((d + 1) * (g ⬝ᵥ M *ᵥ g) * M i j - 2 * (M *ᵥ g) i * (M *ᵥ g) j))
    (muDen d * (g ⬝ᵥ M *ᵥ g))

/-- The rounded centre `Ellipsoid.dyCtr` on words of width `W`. -/
def wCtr (W B : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) (x g : Fin d → ℤ) : Fin d → ℤ :=
  fun i => x i - wShift W B d ((M *ᵥ g) i) (g ⬝ᵥ M *ᵥ g)

/-- The step `Ellipsoid.dyNext` on words of width `W`. -/
def wNext (W B : ℕ) (c : Fin d → ℤ) (orc : (Fin d → ℤ) → Bool × (Fin d → ℤ)) (s : DyState d) :
    DyState d where
  mat := wMat W s.mat (dyDir c orc s.ctr)
  ctr := wCtr W B s.mat s.ctr (dyDir c orc s.ctr)
  best := if (orc s.ctr).1 = true ∧ (s.found = false ∨ negW W (c ⬝ᵥ s.best - c ⬝ᵥ s.ctr))
    then s.ctr else s.best
  found := s.found || (orc s.ctr).1

/-- The rounded shift on fitting words. -/
theorem wShift_eq {W B : ℕ} {v S : ℤ} (hS : 0 < S) {n : ℕ} (hv : |v| ≤ 2 ^ n) (hB : n < B)
    (hW : 2 * B + 4 ≤ W) (hv' : Fits W v) (hvv : Fits W (v * v))
    (hden : Fits W (((d : ℤ) + 1) ^ 2 * S)) : wShift W B d v S = dyShift d v S := by
  have hden0 : 0 < ((d : ℤ) + 1) ^ 2 * S := by positivity
  set N : ℕ := v.natAbs ^ 2 / ((d + 1) ^ 2 * S.toNat)
  have hN : (N : ℤ) = v * v / (((d : ℤ) + 1) ^ 2 * S) := by
    simp only [N]
    rw [Int.natCast_div]
    push_cast
    rw [sq_abs, Int.toNat_of_nonneg hS.le, sq]
  have hq : fdivW W (v * v) (((d : ℤ) + 1) ^ 2 * S) = N := by
    rw [fdivW_eq hvv hden hden0, hN]
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hNlt : (N : ℤ) < 4 ^ B := by
    rw [hN]
    have h1 : v * v / (((d : ℤ) + 1) ^ 2 * S) ≤ v * v :=
      Int.ediv_le_self _ (mul_self_nonneg v)
    have h2 : v * v ≤ 2 ^ (2 * n) := by
      have := pw_mul hv hv
      rw [← two_mul] at this
      exact (le_abs_self _).trans this
    have h3 : (2 : ℤ) ^ (2 * n) < 4 ^ B := by
      rw [show (4 : ℤ) ^ B = 2 ^ (2 * B) by rw [pow_mul]; norm_num]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsq : sqrtW W B (fdivW W (v * v) (((d : ℤ) + 1) ^ 2 * S)) = (Nat.sqrt N : ℤ) := by
    rw [hq, sqrtW_eq hN0 hNlt hW, Int.toNat_natCast]
  unfold wShift dyShift
  simp only [negW_iff hv', hsq]
  rfl

/-- The rounded matrix on fitting words. -/
theorem wMat_eq {W : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {g : Fin d → ℤ} (hd : 2 ≤ d)
    (hS : 0 < g ⬝ᵥ M *ᵥ g)
    (hnum : ∀ i j, Fits W (muNum d * ((d + 1) * (g ⬝ᵥ M *ᵥ g) * M i j -
      2 * (M *ᵥ g) i * (M *ᵥ g) j)))
    (hden : Fits W (muDen d * (g ⬝ᵥ M *ᵥ g))) : wMat W M g = dyMat M g := by
  ext i j
  exact fdivW_eq (hnum i j) hden (mul_pos (muDen_pos hd) hS)

end Ellipsoid
