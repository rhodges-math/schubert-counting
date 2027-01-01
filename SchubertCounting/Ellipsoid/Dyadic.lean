module

public import SchubertCounting.Ellipsoid.Params
public import SchubertCounting.Ellipsoid.Vertices

/-!
# The dyadic step

The ellipsoid method is run on dyadic states: the matrix is `A = Â/4^p` and the centre is
`a = â/2^p` for an integer matrix `Â` and an integer vector `â` (Grötschel, Lovász and
Schrijver, *Geometric Algorithms and Combinatorial Optimization*, §3.2, where the iterates are
rounded to `p` binary digits). For an integer cut direction `g` put `v = Â g` and `S = gᵀ Â g`.
The step with blow-up `μ = 1 + 1/(8d(d + 1))` is computed exactly with integer arithmetic:

* the new matrix is `⌊μ d²/(d² − 1) (Âᵢⱼ − 2 vᵢ vⱼ/((d + 1) S))⌋` (`Ellipsoid.dyMat`), a single
  floor of a quotient of integers;
* the new centre is `âᵢ − yᵢ` where `yᵢ = ⌊|vᵢ|/((d + 1)√S)⌋` with the sign of `vᵢ`
  (`Ellipsoid.dyShift`), computed as the integer square root of `⌊vᵢ²/((d + 1)² S)⌋`.

The rounded matrix differs from `μ A*` by at most `4^{−p}` in every entry and the rounded centre
from `a*` by less than `2^{−p}` in every coordinate, so the dyadic step is a rounded step of a
run (`Ellipsoid.dyadic_runStep`) as soon as `4^{−p} ≤ ε` and `d 4^{−p} ≤ δ² λ*`.

## Main definitions

* `Ellipsoid.dyA`, `Ellipsoid.dyV`: the real matrix and vector of a dyadic state.
* `Ellipsoid.dyMat`, `Ellipsoid.dyShift`, `Ellipsoid.dyCtr`: the integer step.

## Main results

* `Ellipsoid.dyadic_runStep`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- The real matrix `Â/4^p` of an integer matrix. -/
noncomputable def dyA (p : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (M i j : ℝ) / 4 ^ p

/-- The real vector `â/2^p` of an integer vector. -/
noncomputable def dyV (p : ℕ) (x : Fin d → ℤ) : Fin d → ℝ := fun i => (x i : ℝ) / 2 ^ p

/-- The numerator `(8d(d + 1) + 1) d²` of `μ d²/(d² − 1)`. -/
def muNum (d : ℕ) : ℤ := (8 * d * (d + 1) + 1) * d ^ 2

/-- The denominator `8d(d + 1)(d² − 1)(d + 1)` of `μ d²/((d² − 1)(d + 1))`. -/
def muDen (d : ℕ) : ℤ := 8 * d * (d + 1) * ((d : ℤ) ^ 2 - 1) * (d + 1)

/-- The rounded matrix of the dyadic step: `⌊μ d²/(d² − 1) (Âᵢⱼ − 2 vᵢ vⱼ/((d + 1) S))⌋` with
`v = Â g` and `S = gᵀ Â g`. -/
def dyMat (M : Matrix (Fin d) (Fin d) ℤ) (g : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => muNum d * ((d + 1) * (g ⬝ᵥ M *ᵥ g) * M i j - 2 * (M *ᵥ g) i * (M *ᵥ g) j) /
    (muDen d * (g ⬝ᵥ M *ᵥ g))

/-- The rounded shift `⌊|v|/((d + 1)√S)⌋` of a centre coordinate, with the sign of `v`: the
integer square root of `⌊v²/((d + 1)² S)⌋`. -/
def dyShift (d : ℕ) (v S : ℤ) : ℤ :=
  if v < 0 then -(Nat.sqrt (v.natAbs ^ 2 / ((d + 1) ^ 2 * S.toNat)) : ℤ)
  else (Nat.sqrt (v.natAbs ^ 2 / ((d + 1) ^ 2 * S.toNat)) : ℤ)

/-- The rounded centre of the dyadic step: `âᵢ − yᵢ`. -/
def dyCtr (M : Matrix (Fin d) (Fin d) ℤ) (x g : Fin d → ℤ) : Fin d → ℤ :=
  fun i => x i - dyShift d ((M *ᵥ g) i) (g ⬝ᵥ M *ᵥ g)

/-- The product of a dyadic matrix with an integer vector. -/
theorem mulVec_dyA (p : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) (g : Fin d → ℤ) :
    dyA p M *ᵥ cvec g = fun i => (((M *ᵥ g) i : ℤ) : ℝ) / 4 ^ p := by
  ext i
  simp only [dyA, mulVec, dotProduct, cvec]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form of a dyadic matrix at an integer vector. -/
theorem form_dyA (p : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) (g : Fin d → ℤ) :
    form (dyA p M) (cvec g) = ((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ) / 4 ^ p := by
  rw [form, bil, mulVec_dyA]
  simp only [dotProduct, cvec]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The exact blown-up cut matrix of a dyadic state, entrywise. -/
theorem parMu_smul_cutMatrix (hd : 2 ≤ d) (p : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (g : Fin d → ℤ) (hS : g ⬝ᵥ M *ᵥ g ≠ 0) (i j : Fin d) :
    (parMu d • cutMatrix (dyA p M) (cvec g)) i j =
      ((muNum d * ((d + 1) * (g ⬝ᵥ M *ᵥ g) * M i j - 2 * (M *ᵥ g) i * (M *ᵥ g) j) : ℤ) : ℝ) /
        ((muDen d * (g ⬝ᵥ M *ᵥ g) : ℤ) : ℝ) / 4 ^ p := by
  have hD := two_le_cast hd
  have hSr : ((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hS
  have h1 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) + 1 ≠ 0 := by linarith
  simp only [cutMatrix, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    mulVec_dyA, form_dyA, dyA]
  unfold parMu parX dil muNum muDen
  push_cast
  field_simp

/-- The exact centre of the cut at a dyadic state, coordinatewise. -/
theorem cutCenter_dyadic (p : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) (x g : Fin d → ℤ)
    (hS : 0 < g ⬝ᵥ M *ᵥ g) (i : Fin d) :
    cutCenter (dyA p M) (dyV p x) (cvec g) i =
      ((x i : ℝ) - ((M *ᵥ g) i : ℝ) / (((d : ℝ) + 1) *
        Real.sqrt ((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ))) / 2 ^ p := by
  have hSr : (0 : ℝ) < ((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ) := by exact_mod_cast hS
  have hsq : Real.sqrt ((((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ)) / 4 ^ p) =
      Real.sqrt ((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ) / 2 ^ p := by
    rw [Real.sqrt_div' _ (by positivity), show (4 : ℝ) ^ p = (2 ^ p) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hs0 : 0 < Real.sqrt ((g ⬝ᵥ M *ᵥ g : ℤ) : ℝ) := Real.sqrt_pos.mpr hSr
  simp only [cutCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_dyA, form_dyA, hsq,
    dyV]
  have h4 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  rw [h4]
  field_simp

/-- **The rounded shift.** For `S > 0`, `|v/((d + 1)√S) − y| < 1` for the shift `y`. -/
theorem abs_sub_dyShift_lt (v S : ℤ) (hS : 0 < S) :
    |(v : ℝ) / (((d : ℝ) + 1) * Real.sqrt S) - dyShift d v S| < 1 := by
  set Q : ℕ := (d + 1) ^ 2 * S.toNat
  set n : ℕ := v.natAbs ^ 2 / Q
  set y : ℕ := Nat.sqrt n
  have hSn : ((S.toNat : ℕ) : ℝ) = S := by exact_mod_cast Int.toNat_of_nonneg hS.le
  have hQ : 0 < Q := Nat.mul_pos (by positivity) (by omega)
  have hQr : (Q : ℝ) = ((d : ℝ) + 1) ^ 2 * S := by simp only [Q]; push_cast; rw [hSn]
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  set w : ℝ := (v.natAbs : ℝ) / (((d : ℝ) + 1) * Real.sqrt S)
  have hw0 : 0 ≤ w := by positivity
  have hw2 : w ^ 2 = (v.natAbs : ℝ) ^ 2 / Q := by
    rw [hQr, div_pow, mul_pow, Real.sq_sqrt hSr.le]
  have hn1 : (n : ℝ) ≤ w ^ 2 := by
    rw [hw2]
    have := Nat.cast_div_le (α := ℝ) (m := v.natAbs ^ 2) (n := Q)
    push_cast at this
    exact this
  have hn2 : w ^ 2 < n + 1 := by
    rw [hw2, div_lt_iff₀ (by exact_mod_cast hQ)]
    have h := Nat.lt_mul_div_succ (v.natAbs ^ 2) hQ
    have h' : ((v.natAbs ^ 2 : ℕ) : ℝ) < (Q : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hy1 : (y : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hy2 : (n : ℝ) + 1 ≤ ((y : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' n
    have : n + 1 ≤ (y + 1) ^ 2 := this
    exact_mod_cast this
  have hyw : (y : ℝ) ≤ w := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hw0 (two_ne_zero)]; linarith
  have hwy : w < y + 1 := by
    rw [← pow_lt_pow_iff_left₀ hw0 (by positivity) (two_ne_zero)]; linarith
  unfold dyShift
  by_cases hv : v < 0
  · simp only [hv, ↓reduceIte]
    have hva : (v : ℝ) = -(v.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hv), neg_neg]
    have : (v : ℝ) / (((d : ℝ) + 1) * Real.sqrt S) = -w := by rw [hva, neg_div]
    rw [this]
    push_cast
    rw [abs_lt]; constructor <;> linarith
  · simp only [hv, ↓reduceIte]
    have hva : (v : ℝ) = (v.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.mp hv)]
    have : (v : ℝ) / (((d : ℝ) + 1) * Real.sqrt S) = w := by rw [hva]
    rw [this]
    push_cast
    rw [abs_lt]; constructor <;> linarith

/-- The floor of a quotient by a positive integer is within one below the quotient. -/
theorem abs_ediv_sub_le (N D : ℤ) (hD : 0 < D) : |((N / D : ℤ) : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (N / D) * D ≤ N := Int.ediv_mul_le N hD.ne'
  have h2 : N < (N / D + 1) * D := by
    have := Int.lt_ediv_add_one_mul_self N hD
    linarith
  have h1' : ((N / D : ℤ) : ℝ) * D ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) < (((N / D : ℤ) : ℝ) + 1) * D := by exact_mod_cast h2
  have h3 : (N : ℝ) / D < ((N / D : ℤ) : ℝ) + 1 := by rw [div_lt_iff₀ hDr]; linarith
  have h4 : ((N / D : ℤ) : ℝ) ≤ (N : ℝ) / D := by rw [le_div_iff₀ hDr]; linarith
  rw [abs_le]
  constructor <;> linarith

/-- The denominator of the rounded matrix update is positive. -/
theorem muDen_pos (hd : 2 ≤ d) : 0 < muDen d := by
  have h0 : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℤ) < (d : ℤ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℤ) < 8 * d * (d + 1) := by positivity
  exact mul_pos (mul_pos h2 h1) (by positivity)

/-- A nonzero integer vector is nonzero as a real vector. -/
theorem cvec_ne_zero {g : Fin d → ℤ} (hg : g ≠ 0) : cvec g ≠ 0 := by
  intro h
  apply hg
  funext j
  have := congrFun h j
  simp only [cvec, Pi.zero_apply, Int.cast_eq_zero] at this
  exact this

/-- **The dyadic step is a rounded step.** Let `Â` be symmetric, `g ≠ 0` an integer cut
direction (`−c` at a centre in `P`, separating otherwise) with `gᵀ Â g > 0`. If
`4^{−p} ≤ ε` and `d 4^{−p} ≤ δ² λ*`, the dyadic step from `(Â/4^p, â/2^p)` is a step of a run
with blow-up `μ = 1 + 1/(8d(d + 1))`. -/
theorem dyadic_runStep (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} {c : Fin d → ℤ} {ε δ lam : ℝ}
    {p : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} (hM : Mᵀ = M) {x g : Fin d → ℤ}
    (hS : 0 < g ⬝ᵥ M *ᵥ g) (hg0 : g ≠ 0) (hin : dyV p x ∈ P → g = -c)
    (hout : dyV p x ∉ P → ∀ y ∈ P, cvec g ⬝ᵥ y ≤ cvec g ⬝ᵥ dyV p x)
    (hε : 1 / 4 ^ p ≤ ε) (hδ : (d : ℝ) / 4 ^ p ≤ δ ^ 2 * (lamRatio d * lam)) :
    RunStep P (cvec c) (parMu d) ε δ lam (dyA p M) (dyV p x) (dyA p (dyMat M g))
      (dyV p (dyCtr M x g)) := by
  set S := g ⬝ᵥ M *ᵥ g with hSdef
  have hden : 0 < muDen d * S := mul_pos (muDen_pos hd) hS
  have hMji : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa [transpose_apply] using this
  set Δ := dyA p (dyMat M g) - parMu d • cutMatrix (dyA p M) (cvec g)
  have hΔ : ∀ i j, Δ i j = (((muNum d * ((d + 1) * S * M i j - 2 * (M *ᵥ g) i * (M *ᵥ g) j)) /
      (muDen d * S) : ℤ) : ℝ) / 4 ^ p - ((muNum d * ((d + 1) * S * M i j -
      2 * (M *ᵥ g) i * (M *ᵥ g) j) : ℤ) : ℝ) / ((muDen d * S : ℤ) : ℝ) / 4 ^ p := fun i j => by
    simp only [Δ, Matrix.sub_apply]
    rw [parMu_smul_cutMatrix hd p M g hS.ne' i j]
    rfl
  set t := dyV p (dyCtr M x g) - cutCenter (dyA p M) (dyV p x) (cvec g)
  have ht : ∀ i, t i = (((M *ᵥ g) i : ℝ) / (((d : ℝ) + 1) * Real.sqrt (S : ℝ)) -
      dyShift d ((M *ᵥ g) i) S) / 2 ^ p := fun i => by
    simp only [t, Pi.sub_apply]
    rw [cutCenter_dyadic p M x g hS i]
    simp only [dyV, dyCtr]
    push_cast
    ring
  refine ⟨cvec g, cvec_ne_zero hg0, fun h => by rw [hin h]; ext j; simp [cvec], hout, Δ, t,
    ?_, fun i j => ?_, ?_, by simp [Δ], by simp [t]⟩
  · ext i j
    rw [transpose_apply, hΔ, hΔ, hMji]
    congr 4 <;> ring
  · rw [hΔ, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ p)]
    refine le_trans ?_ hε
    exact div_le_div_of_nonneg_right (abs_ediv_sub_le _ _ hden) (by positivity)
  · refine le_trans ?_ hδ
    have hti : ∀ i, t i * t i ≤ 1 / 4 ^ p := fun i => by
      rw [ht i, ← sq, div_pow, show ((2 : ℝ) ^ p) ^ 2 = 4 ^ p by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := abs_sub_dyShift_lt (d := d) ((M *ᵥ g) i) S hS
      rw [← sq_abs]
      nlinarith [abs_nonneg ((((M *ᵥ g) i : ℤ) : ℝ) / (((d : ℝ) + 1) * Real.sqrt (S : ℝ)) -
        dyShift d ((M *ᵥ g) i) S)]
    calc t ⬝ᵥ t = ∑ i, t i * t i := rfl
      _ ≤ ∑ _i : Fin d, 1 / 4 ^ p := Finset.sum_le_sum fun i _ => hti i
      _ = (d : ℝ) / 4 ^ p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Ellipsoid
