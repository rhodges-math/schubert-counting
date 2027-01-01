module

public import SchubertCounting.Paper.CountingPrimeDataScalar
public import SchubertCounting.Paper.CountingPrimeSelect
public import SchubertCounting.Paper.CountingPrimeScalar

/-!
# The numerators of the square of a label, and their reductions

* `labelNum_eval`: over a field, when `Δ ≠ 0`, the anchor columns of `E adj(H)` are the Cramer
  numerators `M adj(M_J)` (`cramerNumZ`) at the parameters.
* `eval_coeff_redMod`: at `q_i ↦ π^{κ_i}` over a `𝔽_p`-algebra, the coefficient at `π^{k - c}`
  of an integer polynomial is the reduction mod `p` of its cost polynomial (`costPoly κ c`) at
  `k`; so `Δ(π^κ)` and the numerators read the reductions of `scalarDelta` and `scaledNum`.
-/

@[expose] public section

namespace Counting

open Matrix HahnSeries MvPolynomial

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

/-- `M adj(M_J)` over `ℤ[q]` maps to `M(q) adj(M_J(q))`. -/
theorem cramerNumZ_eval {R : Type*} [CommRing R] (q : Fin (numParams a a' z) → R) :
    (cramerNumZ a a' z L).map (eval₂ (Int.castRingHom R) q) =
      paramMatrix a a' z q * adjugate (anchorMatAt a a' z L q) := by
  have e : (⇑(eval₂Hom (Int.castRingHom R) q) ∘ fun i => X i) = q := by
    funext i; simp
  have hadj := RingHom.map_adjugate (eval₂Hom (Int.castRingHom R) q)
    ((formalMatZ a a' z).submatrix (anchorRows z L) id)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hadj
  rw [cramerNumZ, ← coe_eval₂Hom, Matrix.map_mul, hadj, ← Matrix.submatrix_map, formalMatZ,
    paramMatrix_map, e]
  rfl

/-- **The anchor columns of `E adj(H)` are the Cramer numerators** (over a field, `Δ ≠ 0`). -/
theorem labelNum_eval {F : Type*} [Field F] (q : Fin (numParams a a' z) → F)
    (hdet : (labelSq a a' z L q).det ≠ 0) (e : LowerPos n) (w : (chartCols a' z).InitIdx) :
    (labelObs a a' z q * adjugate (labelSq a a' z L q)) e (.inl w) =
      eval₂ (Int.castRingHom F) q (cramerNumZ a a' z L e (allowedEquiv a' z w)) := by
  have hJ : (anchorMatAt a a' z L q).det ≠ 0 := by rwa [← det_labelSq]
  have h := congrFun (congrFun (labelResponse a a' z L q (Ne.isUnit hJ)) e) w
  have hc := congrFun (congrFun (cramerNumZ_eval a a' z L q) e) (allowedEquiv a' z w)
  rw [Matrix.map_apply] at hc
  rw [hc]
  simp only [Matrix.submatrix_apply, id] at h
  have hl : (labelObs a a' z q * (labelSq a a' z L q)⁻¹ * (chartCols a' z).inclJ :
      Matrix (LowerPos n) (chartCols a' z).InitIdx F) e w =
      (labelObs a a' z q * (labelSq a a' z L q)⁻¹) e (.inl w) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [ColSystem.inclJ, Matrix.one_apply]
  rw [hl] at h
  have hA : adjugate (labelSq a a' z L q) = (labelSq a a' z L q).det • (labelSq a a' z L q)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hdet, one_smul]
  have hB : adjugate (anchorMatAt a a' z L q) =
      (anchorMatAt a a' z L q).det • (anchorMatAt a a' z L q)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hJ, one_smul]
  rw [hA, hB, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, h,
    det_labelSq]

variable {p : ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- **Coefficients at `π^κ` are reductions of cost polynomials.** -/
theorem eval_coeff_redMod {d : ℕ} (κ : Fin d → ℤ) (c : ℤ) (P : MvPolynomial (Fin d) ℤ) (k : ℤ) :
    (eval₂ (Int.castRingHom (LaurentSeries K)) (fun i => single (κ i) (1 : K)) P).coeff (k - c) =
      algebraMap (ZMod p) K (redMod p (costPoly κ c P) k) := by
  rw [eval_single_coeff, redMod, Finsupp.mapRange_apply, costPoly_apply, Int.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : ∑ i, (m i : ℤ) * κ i + c = k
  · rw [ite_eq_left (by simp only [nsmul_eq_mul]; omega), ite_eq_left h, map_intCast]
  · rw [ite_eq_right (by simp only [nsmul_eq_mul]; omega), ite_eq_right h, Int.cast_zero, map_zero]

end Counting
