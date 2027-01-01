module

public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution
public import SchubertCounting.Paper.CountingGaussTransferFraction
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Affine changes of the generic tensor coordinates

A constant basis change acting independently on each generic matrix,
followed by translation by an identity matrix, preserves the Gauss
valuation at cost zero for the generic coordinates.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial

variable {F σ ι j : Type*} [Field F] [Fintype j] [DecidableEq j]

local notation "Vars" => (σ ⊕ (ι × j))
local notation "P" => MvPolynomial Vars F
local notation "RF" => FractionRing (MvPolynomial Vars F)

/-- Keep the central variables and apply the same linear change of basis
independently to the coordinates of each matrix. -/
noncomputable def tensorCoordinateImages (Q : Matrix j j F) : Vars → P
  | Sum.inl i => X (Sum.inl i)
  | Sum.inr (i, k) =>
    (Q.map MvPolynomial.C *ᵥ (fun l => X (Sum.inr (i, l)))) k

/-- Applying the inverse basis change restores every variable. -/
theorem leftInverse_tensorCoordinate_aeval (Q : (Matrix j j F)ˣ) :
    Function.LeftInverse
      (MvPolynomial.aeval (tensorCoordinateImages (σ := σ) (ι := ι) (↑Q⁻¹ : Matrix j j F)))
      (MvPolynomial.aeval (tensorCoordinateImages (↑Q : Matrix j j F))) := by
  let p := tensorCoordinateImages (σ := σ) (ι := ι) (↑Q : Matrix j j F)
  let q := tensorCoordinateImages (σ := σ) (ι := ι) (↑Q⁻¹ : Matrix j j F)
  let π : P →ₐ[F] P := MvPolynomial.aeval p
  let ρ : P →ₐ[F] P := MvPolynomial.aeval q
  have h : ρ.comp π = AlgHom.id F P := by
    apply MvPolynomial.algHom_ext
    rintro (i | ⟨i, k⟩)
    · change ρ (π (X (Sum.inl i))) = X (Sum.inl i)
      simp only [π, ρ, aeval_X, p, q, tensorCoordinateImages]
    · change ρ (π (X (Sum.inr (i, k)))) = X (Sum.inr (i, k))
      rw [show π (X (Sum.inr (i, k))) = p (Sum.inr (i, k)) from aeval_X _ _]
      change ρ.toRingHom (((↑Q : Matrix j j F).map C *ᵥ
        (fun l : j => X (Sum.inr (i, l)))) k) = _
      rw [RingHom.map_mulVec]
      have hC : (((↑Q : Matrix j j F).map C).map ρ.toRingHom) = (↑Q : Matrix j j F).map C := by
        apply Matrix.ext
        intro s t
        exact ρ.commutes ((↑Q : Matrix j j F) s t)
      have hV : ρ.toRingHom ∘ (fun l : j => (X (Sum.inr (i, l)) : P)) =
          ((↑Q⁻¹ : Matrix j j F).map C) *ᵥ (fun l => X (Sum.inr (i, l))) := by
        funext l
        exact aeval_X q (Sum.inr (i, l))
      rw [hC, hV, mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  exact fun f => DFunLike.congr_fun h f

variable [Fintype σ] [Fintype ι]

omit [DecidableEq j] in
private theorem tensorCoordinateImages_nondecreasing (ν : AddValuation F (WithTop ℝ))
    (hν : ∀ a : F, 0 ≤ ν a) (w : Vars → ℝ) (hw : ∀ i k, w (Sum.inr (i, k)) = 0)
    (Q : Matrix j j F) (x : Vars) :
    (w x : WithTop ℝ) ≤ weightedGaussVal ν (gaussCosts w) (tensorCoordinateImages Q x) := by
  rcases x with x | ⟨i, k⟩
  · rw [tensorCoordinateImages, weightedGaussVal_X]
  rw [hw, WithTop.coe_zero, tensorCoordinateImages, Matrix.mulVec, dotProduct]
  apply (weightedGaussVal ν (gaussCosts w)).map_le_sum
  intro l _
  rw [AddValuation.map_mul, Matrix.map_apply, weightedGaussVal_C, weightedGaussVal_X, hw,
    WithTop.coe_zero, add_zero]
  exact hν _

/-- A simultaneous invertible linear coordinate change preserves the
weighted valuation when all the changed variables have cost zero. -/
theorem weightedGaussVal_tensorCoordinate_aeval (ν : AddValuation F (WithTop ℝ))
    (hν : ∀ a : F, 0 ≤ ν a) (w : Vars → ℝ) (hw : ∀ i k, w (Sum.inr (i, k)) = 0)
    (Q : (Matrix j j F)ˣ) (p : P) :
    weightedGaussVal ν (gaussCosts w)
        (MvPolynomial.aeval (tensorCoordinateImages (↑Q : Matrix j j F)) p) =
      weightedGaussVal ν (gaussCosts w) p :=
  weightedGaussVal_aeval_eq ν w _ _ (tensorCoordinateImages_nondecreasing ν hν w hw _)
    (tensorCoordinateImages_nondecreasing ν hν w hw _) (leftInverse_tensorCoordinate_aeval Q) p

omit [Fintype σ] [Fintype ι] in
/-- The simultaneous split-coordinate change, with an optional constant
translation for each scalar entry. -/
noncomputable def affineTensorCoordinateHom (Q : (Matrix j j F)ˣ) (d : Vars → F) : P →ₐ[F] P :=
  (MvPolynomial.aeval (tensorCoordinateImages (↑Q : Matrix j j F))).comp
    (MvPolynomial.aeval (fun i => X i + C (d i)))

omit [Fintype σ] [Fintype ι] in
/-- The affine split-coordinate substitution is injective. -/
theorem affineTensorCoordinateHom_injective (Q : (Matrix j j F)ˣ) (d : Vars → F) :
    Function.Injective (affineTensorCoordinateHom Q d) := by
  let r := MvPolynomial.aeval (R := F) (fun i => X i - C (d i))
  let p := MvPolynomial.aeval (R := F) (fun i => X i + C (d i))
  have h : r.comp p = AlgHom.id F P := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [r, p, MvPolynomial.algebraMap_eq]
  exact (leftInverse_tensorCoordinate_aeval Q).injective.comp
    (Function.LeftInverse.injective (f := p) (g := r) fun x => DFunLike.congr_fun h x)

/-- At common cost zero the affine change preserves all weighted
polynomial values. -/
theorem weightedGaussVal_affineTensorCoordHom (ν : AddValuation F (WithTop ℝ))
    (hν : ∀ a : F, 0 ≤ ν a) (w : Vars → ℝ) (hw : ∀ i k, w (Sum.inr (i, k)) = 0)
    (Q : (Matrix j j F)ˣ) (d : Vars → F) (hd : ∀ i, (w i : WithTop ℝ) ≤ ν (d i)) (p : P) :
    weightedGaussVal ν (gaussCosts w) (affineTensorCoordinateHom Q d p) =
      weightedGaussVal ν (gaussCosts w) p := by
  rw [affineTensorCoordinateHom, AlgHom.comp_apply,
      weightedGaussVal_tensorCoordinate_aeval ν hν w hw,
    weightedGaussVal_translate_zero_cost ν w d hd]

omit [Fintype σ] [Fintype ι] in
/-- Extend the split-coordinate change to rational functions. -/
noncomputable def affineTensorFractionHom (Q : (Matrix j j F)ˣ) (d : Vars → F) : RF →+* RF :=
  IsFractionRing.lift (g := (algebraMap P RF).comp (affineTensorCoordinateHom Q d).toRingHom)
    ((FaithfulSMul.algebraMap_injective P RF).comp (affineTensorCoordinateHom_injective Q d))

end Counting.GaussSeries
