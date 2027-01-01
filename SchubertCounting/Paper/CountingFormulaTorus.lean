module

public import SchubertCounting.TorusEquations.Main
public import SchubertCounting.SeriesFields.Main

/-!
# The reduced equations on the torus (proof of Theorem 1.5)

The reduced equations of a consistent label have the form `A_k r^{β_k} = B_k r^{γ_k}` with
nonzero constants, i.e. `r^{α_k} = A_k / B_k` with `α_k = γ_k - β_k` the rows of `𝓔`.
* `card_torusZeros`: when `det 𝓔 ≠ 0` they have exactly `|det 𝓔|` solutions on the torus
  (integer row and column operations reducing `𝓔` to Smith normal form,
  `TorusEquations.card_monomialMap_eq`);
* `isUnit_det_jacobianAt`: at each solution the Jacobian is `-diag(A r^β) 𝓔 diag(r)⁻¹`, so it is
  invertible ("the logarithmic Jacobian is `𝓔` up to invertible row scalings").
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {d : ℕ}

/-- The reduced equation `A r^β - B r^γ`. -/
noncomputable def torusPoly (A B : ℂ) (β γ : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℂ :=
  monomial β A - monomial γ B

/-- The exponent matrix `𝓔` with rows `γ_k - β_k`. -/
def torusExp (β γ : Fin d → Fin d →₀ ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun k j => (γ k j : ℤ) - β k j

/-- The value of a monomial at a point. -/
theorem eval_monomial_fin (x : Fin d → ℂ) (s : Fin d →₀ ℕ) (a : ℂ) :
    eval x (monomial s a) = a * ∏ j, x j ^ s j := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

/-- **On the torus** the reduced equation is `r^{γ - β} = A / B`. -/
theorem eval_torusPoly_eq_zero_iff {A B : ℂ} (hB : B ≠ 0) (β γ : Fin d →₀ ℕ) (x : Fin d → ℂˣ) :
    eval (fun j => (x j : ℂ)) (torusPoly A B β γ) = 0 ↔
      ((∏ j, x j ^ ((γ j : ℤ) - β j) : ℂˣ) : ℂ) = A / B := by
  have hX : (∏ j, (x j : ℂ) ^ β j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (x j).ne_zero
  have h1 : ((∏ j, x j ^ ((γ j : ℤ) - β j) : ℂˣ) : ℂ) =
      (∏ j, (x j : ℂ) ^ γ j) / ∏ j, (x j : ℂ) ^ β j := by
    rw [Units.coe_prod]
    simp only [zpow_sub, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [torusPoly, map_sub, eval_monomial_fin, eval_monomial_fin, sub_eq_zero, h1,
    div_eq_div_iff hX hB]
  constructor <;> intro h <;> linear_combination -h

variable (A B : Fin d → ℂ) (β γ : Fin d → Fin d →₀ ℕ)

/-- **The number of solutions on the torus** is `|det 𝓔|`. -/
theorem card_torusZeros (hA : ∀ k, A k ≠ 0) (hB : ∀ k, B k ≠ 0) (hP : (torusExp β γ).det ≠ 0) :
    Nat.card {ρ : Fin d → ℂ // (∀ j, ρ j ≠ 0) ∧
      ∀ k, eval ρ (torusPoly (A k) (B k) (β k) (γ k)) = 0} = (torusExp β γ).det.natAbs := by
  rw [← TorusEquations.card_monomialMap_eq (K := ℂ) (torusExp β γ) hP
    fun k => Units.mk0 (A k / B k) (div_ne_zero (hA k) (hB k))]
  refine Nat.card_congr
    { toFun := fun ρ => ⟨fun j => Units.mk0 (ρ.1 j) (ρ.2.1 j), funext fun k => Units.ext ?_⟩
      invFun := fun x => ⟨fun j => (x.1 j : ℂ), fun j => (x.1 j).ne_zero, fun k => ?_⟩
      left_inv := fun ρ => Subtype.ext (funext fun j => rfl)
      right_inv := fun x => Subtype.ext (funext fun j => Units.ext rfl) }
  · have := (eval_torusPoly_eq_zero_iff (hB k) (β k) (γ k)
      fun j => Units.mk0 (ρ.1 j) (ρ.2.1 j)).1 (by simpa using ρ.2.2 k)
    simpa [TorusEquations.monomialMap_apply, torusExp] using this
  · refine (eval_torusPoly_eq_zero_iff (hB k) (β k) (γ k) x.1).2 ?_
    have := congrArg Units.val (congrFun x.2 k)
    simpa [TorusEquations.monomialMap_apply, torusExp] using this

/-- **The Jacobian at a solution on the torus is invertible** when `det 𝓔 ≠ 0`. -/
theorem isUnit_det_jacobianAt (hA : ∀ k, A k ≠ 0) (hP : (torusExp β γ).det ≠ 0)
    {ρ : Fin d → ℂ} (hρ : ∀ j, ρ j ≠ 0)
    (h0 : ∀ k, eval ρ (torusPoly (A k) (B k) (β k) (γ k)) = 0) :
    IsUnit (SeriesFields.jacobianAt (fun k => torusPoly (A k) (B k) (β k) (γ k)) ρ).det := by
  set lam : Fin d → ℂ := fun k => A k * ∏ j, ρ j ^ β k j
  have hlam : ∀ k, lam k ≠ 0 := fun k =>
    mul_ne_zero (hA k) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hρ j))
  have hJ : SeriesFields.jacobianAt (fun k => torusPoly (A k) (B k) (β k) (γ k)) ρ *
      Matrix.diagonal ρ = -(Matrix.diagonal lam * (torusExp β γ).map (Int.cast : ℤ → ℂ)) := by
    ext k j
    have hk := h0 k
    rw [torusPoly, map_sub, eval_monomial_fin, eval_monomial_fin, sub_eq_zero] at hk
    have he := congrArg (eval ρ) (TorusEquations.X_mul_pderiv_monomial j (β k) (A k))
    have he' := congrArg (eval ρ) (TorusEquations.X_mul_pderiv_monomial j (γ k) (B k))
    simp only [map_mul, eval_X, eval_monomial_fin] at he he'
    rw [Matrix.mul_diagonal, SeriesFields.jacobianAt, Matrix.of_apply, torusPoly, map_sub,
      map_sub, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.map_apply, torusExp]
    push_cast
    simp only [lam]
    linear_combination (he - he') + (γ k j : ℂ) * hk
  have hdet := congrArg Matrix.det hJ
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_neg, Matrix.det_mul, Matrix.det_diagonal,
    ← Int.cast_det] at hdet
  refine isUnit_iff_ne_zero.2 fun h => ?_
  rw [h, zero_mul] at hdet
  have : (-1 : ℂ) ^ Fintype.card (Fin d) * ((∏ k, lam k) * ((torusExp β γ).det : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun k _ => hlam k) (Int.cast_ne_zero.2 hP))
  exact this hdet.symm

end Counting
