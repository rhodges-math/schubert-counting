module

public import SchubertCounting.Paper.CountingGaussTransferGaussSplit
public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution
public import SchubertCounting.Paper.CountingCharTwoShift

/-! # Isolating a scalar coordinate with the anchors left free -/

@[expose] public section

namespace Counting

open MvPolynomial GaussSeries

variable {K E β ι : Type*} [Field K] [Field E]

/-- Reordering a split list of parameters places the anchors with the one
parameter retained as a polynomial variable. -/
def separateAnchors (β ι : Type*) : ((Unit ⊕ β) ⊕ ι) ≃ ((Unit ⊕ ι) ⊕ β) where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  left_inv := by rintro ((u | b) | j) <;> rfl
  right_inv := by rintro ((u | j) | b) <;> rfl

/-- Isolate the first parameter by passing the other parameters to the
coefficient field. -/
noncomputable def scalarSliceHom (φ : MvPolynomial β K →+* E) :
    MvPolynomial (Unit ⊕ β) K →+* MvPolynomial Unit E :=
  (MvPolynomial.map φ).comp (MvPolynomial.sumRingEquiv K Unit β).toRingHom

/-- Isolate the first parameter while keeping all the anchor variables. -/
noncomputable def scalarSliceGraphHom (φ : MvPolynomial β K →+* E) :
    MvPolynomial ((Unit ⊕ β) ⊕ ι) K →+* MvPolynomial (Unit ⊕ ι) E :=
  (MvPolynomial.map φ).comp ((MvPolynomial.sumRingEquiv K (Unit ⊕ ι) β).toRingHom.comp
    (rename (separateAnchors β ι)).toRingHom)

/-- The slice homomorphism sends a constant `c` to the constant `φ c`. -/
@[simp] theorem scalarSliceHom_C (φ : MvPolynomial β K →+* E) (c : K) :
    scalarSliceHom φ (C c) = C (φ (C c)) := by
  simp [scalarSliceHom]

/-- The slice homomorphism keeps the distinguished parameter as the variable. -/
@[simp] theorem scalarSliceHom_X_inl (φ : MvPolynomial β K →+* E) (j : Unit) :
    scalarSliceHom φ (X (Sum.inl j)) = X j := by
  simp [scalarSliceHom]

/-- The slice homomorphism sends the other parameters to constants through `φ`. -/
@[simp] theorem scalarSliceHom_X_inr (φ : MvPolynomial β K →+* E) (j : β) :
    scalarSliceHom φ (X (Sum.inr j)) = C (φ (X j)) := by
  simp [scalarSliceHom]

/-- The graph slice homomorphism fixes every anchor variable. -/
@[simp] theorem scalarSliceGraphHom_anchor (φ : MvPolynomial β K →+* E) (j : ι) :
    scalarSliceGraphHom φ (X (Sum.inr j)) = X (Sum.inr j) := by
  simp [scalarSliceGraphHom, separateAnchors]

/-- Monomial costs pulled back along a renaming of the variables are the costs of the composed
weights. -/
theorem gaussCosts_comp_mapDomain_real (f : α → β) (w : β → ℝ) :
    (gaussCosts w).comp (Finsupp.mapDomain.addMonoidHom f) =
      gaussCosts (w ∘ f) := by
  classical
  apply Finsupp.addHom_ext
  intro j m
  change gaussCosts w ((Finsupp.single j m).mapDomain f) = gaussCosts (w ∘ f) (Finsupp.single j m)
  rw [Finsupp.mapDomain_single, gaussCosts_single, gaussCosts_single]
  rfl

end Counting
