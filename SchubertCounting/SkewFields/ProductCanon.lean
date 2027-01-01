module

public import SchubertCounting.SkewFields.ProductMain
public import SchubertCounting.SkewFields.CanonicalComputeSpec

/-! # The full canonical form of a product

A full canonical representation `(α, M, β)` is a representation `SkewFields.LinRep.ofData` on
the states `Fin n`. The product representation is moved to the states `Fin R`
by `SkewFields.LinRep.reindex` and put in full canonical form by the algorithm `canonForm`
(`SkewFields.LinRep.prodCanon`). It is the full canonical representation of the
product (`SkewFields.LinRep.isFullCanon_prodCanon`), and the Hankel rank of the product is at most
`(1 + |𝒜|)(r₁ + r₂)` (`SkewFields.LinRep.hankelRank_mul_le`).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix

namespace LinRep

section Reindex

variable {K L σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]

/-- The representation `(α, M, β)` of the data of a full canonical representation. -/
def ofData {n : ℕ} (α : Fin n → K) (M : L → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    LinRep K L (Fin n) :=
  ⟨α, M, β⟩

omit [Fintype τ] [DecidableEq σ] [DecidableEq τ] [Fintype σ] in
/-- The representation of data `(α, M, β)` represents `w ↦ α M_w β`. -/
theorem eval_ofData {n : ℕ} (α : Fin n → K) (M : L → Matrix (Fin n) (Fin n) K)
    (β : Fin n → K) (w : List L) : (ofData α M β).eval w = (α ᵥ* (w.map M).prod) ⬝ᵥ β :=
  dotProduct_mulVec _ _ _

/-- The same representation on states renamed along `e : σ ≃ τ`. -/
def reindex (e : σ ≃ τ) (R : LinRep K L σ) : LinRep K L τ :=
  ⟨R.start ∘ e.symm, fun ℓ => (R.trans ℓ).submatrix e.symm e.symm, R.term ∘ e.symm⟩

/-- The matrices of a reindexed representation are the reindexed matrices. -/
theorem mat_reindex (e : σ ≃ τ) (R : LinRep K L σ) (w : List L) :
    (R.reindex e).mat w = (R.mat w).submatrix e.symm e.symm := by
  induction w with
  | nil => simp [mat]
  | cons ℓ w ih =>
    rw [mat_cons, mat_cons, ih]
    exact submatrix_mul_equiv _ _ _ _ _

/-- Reindexing the states does not change the represented function. -/
theorem eval_reindex (e : σ ≃ τ) (R : LinRep K L σ) (w : List L) :
    (R.reindex e).eval w = R.eval w := by
  rw [eval, mat_reindex, submatrix_mulVec_equiv (R.mat w) _ e.symm e.symm]
  change (R.start ∘ e.symm) ⬝ᵥ ((R.mat w *ᵥ ((R.term ∘ e.symm) ∘ e.symm.symm)) ∘ e.symm) = _
  rw [comp_equiv_symm_dotProduct]
  simp only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply, eval]

omit [DecidableEq σ] [DecidableEq τ] [Fintype σ] [Fintype τ] in
/-- Reindexing the states preserves positive cycles. -/
theorem positiveCycles_reindex {ι : Type*} [LinearOrder ι] [Fintype ι] {a : ι → ℤ} (e : σ ≃ τ)
    {R : LinRep K (ι × Bool) σ} (h : R.PositiveCycles a) : (R.reindex e).PositiveCycles a :=
  fun i w hw hwalk => h (e.symm i) w hw (hwalk.map e.symm fun _ _ _ hx => hx)

end Reindex

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [Fintype ι] [DecidableEq ι]
  {a : ι → ℤ} {n₁ n₂ : ℕ} (r : List (ι × Bool) → List (ι × Bool) → Prop) [DecidableRel r]

/-- **The product in full canonical form**: the product representation on the
states `Fin R`, put in full canonical form by the algorithm `canonForm`. -/
def prodCanon (R₁ : LinRep k (ι × Bool) (Fin n₁)) (R₂ : LinRep k (ι × Bool) (Fin n₂)) :
    CanonData (ι × Bool) k :=
  let R := (prodRep R₁ R₂).reindex (Fintype.equivFin _)
  canonForm Finset.univ.toList r R.start R.trans R.term

/-- The algorithm `prodCanon` returns the full canonical representation of the product, given
representations of the factors with positive cycles and the well-foundedness of the order `r`
on the prefixes of the product with nonzero derivative. -/
theorem isFullCanon_prodCanon (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    [IsStrictTotalOrder (List (ι × Bool)) r]
    {R₁ : LinRep k (ι × Bool) (Fin n₁)} {R₂ : LinRep k (ι × Bool) (Fin n₂)}
    {f₁ f₂ : SeriesField k ι a}
    (hf₁ : (CentralCoeffs.free k a).wordCoeff f₁ = R₁.eval)
    (hf₂ : (CentralCoeffs.free k a).wordCoeff f₂ = R₂.eval)
    (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a)
    (hwf : WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff (f₁ * f₂) (p ++ s)) ≠ 0 ∧ r p q) :
    IsFullCanon ((CentralCoeffs.free k a).wordCoeff (f₁ * f₂)) r (prodCanon r R₁ R₂).words
      (prodCanon r R₁ R₂).rep.start (prodCanon r R₁ R₂).rep.trans
      (prodCanon r R₁ R₂).rep.term := by
  set R := (prodRep R₁ R₂).reindex (Fintype.equivFin _)
  have key : R.eval = (CentralCoeffs.free k a).wordCoeff (f₁ * f₂) := by
    funext w
    rw [eval_reindex, wordCoeff_mul R₁ R₂ hf₁ hf₂ h₁ h₂]
  have := canonForm_isFullCanon_eval (letters := Finset.univ.toList) (r := r)
    (fun ℓ => Finset.mem_toList.mpr (Finset.mem_univ ℓ)) hR R (by rw [key]; exact hwf)
  rw [key] at this
  exact this

omit [DecidableEq k] in
/-- The rank bound for products: the product has Hankel rank at most `(1 + |𝒜|)(r₁ + r₂)`.
-/
theorem hankelRank_mul_le {σ₁ σ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂]
    [DecidableEq σ₂] {R₁ : LinRep k (ι × Bool) σ₁} {R₂ : LinRep k (ι × Bool) σ₂}
    {f₁ f₂ : SeriesField k ι a}
    (hf₁ : (CentralCoeffs.free k a).wordCoeff f₁ = R₁.eval)
    (hf₂ : (CentralCoeffs.free k a).wordCoeff f₂ = R₂.eval)
    (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) :
    hankelRank ((CentralCoeffs.free k a).wordCoeff (f₁ * f₂)) ≤
      (1 + Fintype.card (ι × Bool)) * (Fintype.card σ₁ + Fintype.card σ₂) := by
  rw [wordCoeff_mul R₁ R₂ hf₁ hf₂ h₁ h₂]
  refine (hankelRank_eval_le _).trans ?_
  rw [card_prodRep, mul_comm]
  norm_cast

end LinRep

end SkewFields
