module

public import SchubertCounting.SkewFields.ProductCoeff

/-! # The representation of a product

`SkewFields.LinRep.prodRep R₁ R₂` is the reduction filter of the cut representation with the
cancellation matrix. If `R₁, R₂` represent the coefficient
functions of `f₁, f₂ ∈ k((F))` and have positive cycles, then `prodRep R₁ R₂` represents `f₁ f₂`
(`SkewFields.LinRep.wordCoeff_mul`), has positive cycles and dimension `(r₁ + r₂)(1 + |𝒜|)`
(`SkewFields.LinRep.card_prodRep`).

Cost (field operations): the cancellation matrix takes `r₁ r₂` iterations with `2 |𝒜|` triple
products each, `O(|𝒜| r₁ r₂ (r₁ + r₂) r₁ r₂)`; the blocks `M_ℓ C` take `O(|𝒜| r₁² r₂)`; the
filter copies `(1 + |𝒜|)²` blocks of each transition matrix.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function Matrix FreeGroup

namespace LinRep

variable {k ι : Type*} [Field k] [LinearOrder ι] [Fintype ι] [DecidableEq ι] {a : ι → ℤ}
  {σ₁ σ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
  (R₁ : LinRep k (ι × Bool) σ₁) (R₂ : LinRep k (ι × Bool) σ₂)

/-- The representation of the product: the reduction filter of the cut representation with the
cancellation matrix. -/
def prodRep : LinRep k (ι × Bool) ((σ₁ ⊕ σ₂) × Option (ι × Bool)) :=
  filter (cutRep R₁ R₂ (cancelMat R₁ R₂))

omit [LinearOrder ι] [Fintype ι] [DecidableEq ι] [DecidableEq σ₁] in
/-- A dot product through the rank-one matrix `β c` factors as a product of dot products. -/
theorem dotProduct_vecMulVec {m n : Type*} [Fintype m] [Fintype n] (x : σ₁ → k)
    (A : Matrix σ₁ m k) (β : m → k) (c y : n → k) :
    x ⬝ᵥ (A *ᵥ (vecMulVec β c *ᵥ y)) = (x ⬝ᵥ (A *ᵥ β)) * (c ⬝ᵥ y) := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

/-- The cut terms: `α M_u C N_v d = ∑_h (α M_{u h} β)(c N_{h⁻¹ v} d)`. -/
theorem cut_term_eq (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) (u v : Word ι) :
    R₁.start ⬝ᵥ (R₁.mat u *ᵥ (cancelMat R₁ R₂ *ᵥ (R₂.mat v *ᵥ R₂.term))) =
      ∑ᶠ h, R₁.eval (u ++ h) * R₂.eval (invRev h ++ v) := by
  let g : Matrix σ₁ σ₂ k →+ k :=
    { toFun := fun X => R₁.start ⬝ᵥ (R₁.mat u *ᵥ (X *ᵥ (R₂.mat v *ᵥ R₂.term)))
      map_zero' := by simp
      map_add' := fun X Y => by simp only [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add] }
  have hfin : (support (cancelTerm R₁ R₂)).Finite := by
    refine (wordsLt (Fintype.card σ₁ * Fintype.card σ₂)).finite_toSet.subset fun h hh => ?_
    rw [Finset.mem_coe, mem_wordsLt]
    by_contra hlt
    exact hh (cancelTerm_eq_zero R₁ R₂ h₁ h₂ (not_lt.mp hlt))
  rw [cancelMat_eq_finsum R₁ R₂ h₁ h₂]
  change g (∑ᶠ h, cancelTerm R₁ R₂ h) = _
  rw [map_finsum g hfin]
  refine finsum_congr fun h => ?_
  change R₁.start ⬝ᵥ (R₁.mat u *ᵥ ((R₁.mat h * vecMulVec R₁.term R₂.start *
    R₂.mat (invRev h)) *ᵥ (R₂.mat v *ᵥ R₂.term))) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec (M := R₁.mat u), dotProduct_vecMulVec,
    eval, eval, mat_append, mat_append, mulVec_mulVec (M := R₂.mat (invRev h))]

/-- **The product representation.** If `R₁, R₂` represent the coefficient functions of `f₁, f₂`
and have positive cycles, then `prodRep R₁ R₂` represents `f₁ f₂`. -/
theorem wordCoeff_mul {f₁ f₂ : SeriesField k ι a}
    (hf₁ : (CentralCoeffs.free k a).wordCoeff f₁ = R₁.eval)
    (hf₂ : (CentralCoeffs.free k a).wordCoeff f₂ = R₂.eval)
    (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) :
    (CentralCoeffs.free k a).wordCoeff (f₁ * f₂) = (prodRep R₁ R₂).eval := by
  classical
  funext w
  rw [prodRep, eval_filter]
  by_cases hw : FreeGroup.IsReduced w
  · rw [ite_eq_left hw, wordCoeff_free, ite_eq_left hw, coeff_mul_eq_splitSum f₁ f₂ hw,
      eval_cutRep, hf₁, hf₂]
    exact Finset.sum_congr rfl fun i _ => (cut_term_eq R₁ R₂ h₁ h₂ _ _).symm
  · rw [CentralCoeffs.wordCoeff_of_not_isReduced _ hw, ite_eq_right hw]

omit [LinearOrder ι] [DecidableEq ι] [DecidableEq σ₁] [DecidableEq σ₂] in
/-- The dimension of the product representation is `(r₁ + r₂)(1 + |𝒜|)`. -/
theorem card_prodRep : Fintype.card ((σ₁ ⊕ σ₂) × Option (ι × Bool)) =
    (Fintype.card σ₁ + Fintype.card σ₂) * (1 + Fintype.card (ι × Bool)) := by
  rw [card_filter, Fintype.card_sum]

end LinRep

end SkewFields
