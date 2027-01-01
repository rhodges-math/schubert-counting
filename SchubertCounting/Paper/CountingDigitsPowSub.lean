module

public import SchubertCounting.Paper.CountingRankOptBound
public import SchubertCounting.Paper.CountingCompletionStrictImage

/-!
# The substitution `π ↦ π^m` (the range in trial coordinates, intermediate costs)

For the reverse inclusions of the range in trial coordinates one first passes to the
intermediate costs `mc`: the substitution `π ↦ π^m` multiplies every finite determinant order by
`m` and preserves singularity.

* `piSub m : D((π)) →+* D((π))`, `π ↦ π^m` (`m ≥ 1`), coefficientwise on exponents
  (`coeffL_piSub_mul`, `coeffL_piSub_of_not_dvd`); it fixes constants (`piSub_C`), sends
  `π^j ↦ π^{mj}` (`piSub_piPow`) and preserves integral series (`isIntL_piSub`);
* `IsOrdDet.piSub`: `orddet σ(M) = m orddet M`;
* `OptData.mulCost m`: the optimization data at the costs `mc`; its incidences are the images
  under `π ↦ π^m` of those at `c` (`rawMat_mulCost`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section PiSub

variable {D : Type*} [DivisionRing D] (m : ℕ) (hm : 0 < m)

/-- `t ↦ t^m` on the exponent group `Multiplicative ℤ`. -/
def expPow : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom m

/-- `(π^t)^m = π^{mt}` on exponents. -/
theorem expPow_ofAdd (t : ℤ) :
    expPow m (Multiplicative.ofAdd t) = Multiplicative.ofAdd (m * t) := by
  simp [expPow, ← ofAdd_nsmul]

include hm in
/-- `t ↦ mt` is injective for `m ≥ 1`. -/
theorem expPow_injective : Function.Injective (expPow m) := fun x y hxy => by
  have h := congrArg Multiplicative.toAdd hxy
  simp only [expPow, powMonoidHom_apply, toAdd_pow, nsmul_eq_mul] at h
  exact Multiplicative.toAdd.injective
    (mul_left_cancel₀ (by exact_mod_cast hm.ne' : ((m : ℕ) : ℤ) ≠ 0) h)

/-- `t ↦ mt` is monotone. -/
theorem expPow_monotone : Monotone (expPow m) := fun x y hxy => by
  simp only [expPow, powMonoidHom_apply]
  exact pow_le_pow_left hxy m

/-- **The substitution `π ↦ π^m`** on `D((π))`. -/
noncomputable def piSub : Laur D →+* Laur D :=
  MNSeries.embDomainHom (expPow m) (expPow_injective m hm) (expPow_monotone m)

/-- The coefficient of `π^{mt}` in `σ(x)` is that of `π^t` in `x`. -/
theorem coeffL_piSub_mul (x : Laur D) (t : ℤ) : coeffL (piSub m hm x) (m * t) = coeffL x t := by
  rw [coeffL, ← expPow_ofAdd]
  exact MNSeries.coeff_embDomain (expPow m) (expPow_injective m hm) (expPow_monotone m) x _

/-- The coefficients of `σ(x)` at exponents not divisible by `m` vanish. -/
theorem coeffL_piSub_of_not_dvd (x : Laur D) {n : ℤ} (hn : ¬ (m : ℤ) ∣ n) :
    coeffL (piSub m hm x) n = 0 := by
  refine MNSeries.coeff_embDomain_of_notMem (expPow m) (expPow_injective m hm)
    (expPow_monotone m) x ?_
  rintro ⟨y, hy⟩
  refine hn ⟨Multiplicative.toAdd y, ?_⟩
  have := congrArg Multiplicative.toAdd hy
  rw [show y = Multiplicative.ofAdd (Multiplicative.toAdd y) from rfl, expPow_ofAdd] at this
  exact this.symm

/-- Coefficients of `σ(x)`, by cases. -/
theorem coeffL_piSub (x : Laur D) (n : ℤ) :
    coeffL (piSub m hm x) n = if (m : ℤ) ∣ n then coeffL x (n / m) else 0 := by
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [coeffL_piSub_mul, Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]
  · exact coeffL_piSub_of_not_dvd m hm x h

/-- `σ(π^j) = π^{mj}`. -/
theorem piSub_piPow (j : ℤ) : piSub m hm (piPow j : Laur D) = piPow (m * j) := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine laur_ext fun n => ?_
  rw [coeffL_piSub, coeffL_piPow]
  by_cases h : (m : ℤ) ∣ n
  · obtain ⟨t, rfl⟩ := h
    simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ hm', coeffL_piPow,
      mul_right_inj' hm']
  · have hn : n ≠ m * j := fun e => h ⟨j, e⟩
    simp only [h, hn, coeffL_piPow, ↓reduceIte]

/-- `σ` fixes the constant series. -/
theorem piSub_C (c : D) : piSub m hm (MNSeries.C c : Laur D) = MNSeries.C c := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine laur_ext fun n => ?_
  rw [coeffL_piSub, coeffL_C]
  by_cases h : (m : ℤ) ∣ n
  · obtain ⟨t, rfl⟩ := h
    simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ hm', coeffL_C,
      mul_eq_zero, hm', false_or]
  · have hn : n ≠ 0 := fun e => h ⟨0, by rw [e, mul_zero]⟩
    simp only [h, hn, coeffL_C, ↓reduceIte]

/-- `σ` preserves integral series. -/
theorem isIntL_piSub {x : Laur D} (hx : IsIntL x) : IsIntL (piSub m hm x) := fun n hn => by
  rw [coeffL_piSub]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]
    refine hx t ?_
    by_contra ht
    have : (0 : ℤ) ≤ m * t := mul_nonneg (by positivity) (not_lt.mp ht)
    omega
  · rfl

/-- `σ` preserves units over `𝒪`. -/
theorem IsIntUnit.piSub {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (Laur D)}
    (h : IsIntUnit M) : IsIntUnit (M.map (piSub m hm)) :=
  isIntUnit_map _ (fun _ hx => isIntL_piSub m hm hx) h

/-- **`orddet σ(M) = m orddet M`.** -/
theorem IsOrdDet.piSub {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (Laur D)} {d : ℤ}
    (h : IsOrdDet M d) : IsOrdDet (M.map (Counting.piSub m hm)) (m * d) := by
  obtain ⟨P, Q, μ, hP, hQ, rfl, hsum⟩ := h
  refine ⟨P.map (Counting.piSub m hm), Q.map (Counting.piSub m hm), fun i => m * μ i,
    hP.piSub m hm, hQ.piSub m hm, ?_, by rw [← Finset.mul_sum, hsum]⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _)]
  congr 3
  funext i
  exact piSub_piPow m hm _

end PiSub

section Map

variable {D D' : Type*} [DivisionRing D] [DivisionRing D'] (φ : D →+* D') (m : ℕ) (hm : 0 < m)

end Map

section Data

variable {k : Type} [Field k] {r s : ℕ} {F : Type} (P : OptData k r s F) (m : ℕ) (hm : 0 < m)

/-- **The optimization data at the costs `mc`.** -/
def OptData.mulCost : OptData k r s F where
  B := P.B
  a := fun i => m * P.a i
  b := fun f => m * P.b f
  g := fun j => m * P.g j

variable {K : Type} [Field K] [Algebra k K]

/-- `σ` fixes the constants of `K`. -/
theorem piSub_constL (c : K) : piSub m hm (constL K r c) = constL K r c :=
  piSub_C m hm _

/-- `σ(π^{a_i} U_i) = π^{m a_i} U_i`. -/
theorem piSub_letterL (a : Fin r → ℤ) (i : Fin r) :
    piSub m hm (letterL K r a i) = letterL K r (fun j => m * a j) i := by
  rw [letterL, letterL, map_mul, piSub_piPow, piSub_C]

/-- The incidences at `mc` are `σ(A_f)`. -/
theorem rawMat_mulCost (f : F) :
    (P.mulCost m).rawMat K f = (P.rawMat K f).map (piSub m hm) := by
  refine Matrix.ext fun i j => ?_
  have h1 : (piSub m hm).comp ((constL K r).comp (algebraMap k K)) =
      (constL K r).comp (algebraMap k K) := RingHom.ext fun c => piSub_constL m hm _
  have h2 : (piSub m hm) ∘ letterL K r P.a = letterL K r (P.mulCost m).a :=
    funext fun i => piSub_letterL m hm P.a i
  simp only [OptData.rawMat, Matrix.map_apply, map_mul, piSub_piPow, map_ncEval, h1, h2]
  rfl

end Data

end Counting
