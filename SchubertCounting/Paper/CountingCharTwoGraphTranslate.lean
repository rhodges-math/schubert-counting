module

public import SchubertCounting.Paper.CountingCharTwoShiftSlice
public import SchubertCounting.Paper.CountingGaussTransferAffineCoords

/-! # Varying the cost of a coordinate translated about a root -/

@[expose] public section

namespace Counting

open MvPolynomial GaussSeries
open scoped Polynomial

variable {E ι α β : Type*} [Field E]

/-- Move the distinguished parameter by a constant, leaving all anchors fixed. -/
noncomputable def scalarGraphTranslate (root : E) :
    MvPolynomial (Unit ⊕ ι) E →ₐ[E] MvPolynomial (Unit ⊕ ι) E :=
  MvPolynomial.aeval (Sum.elim (fun j => X (Sum.inl j) + C root) (X ∘ Sum.inr))

/-- The translation sends the distinguished parameter `X` to `X + root`. -/
@[simp] theorem scalarGraphTranslate_X_inl (root : E) (j : Unit) :
    scalarGraphTranslate (ι := ι) root (X (Sum.inl j)) = X (Sum.inl j) + C root := by
  simp [scalarGraphTranslate]

/-- The translation fixes every anchor variable. -/
@[simp] theorem scalarGraphTranslate_X_inr (root : E) (j : ι) :
    scalarGraphTranslate root (X (Sum.inr j)) = X (Sum.inr j) := by
  simp [scalarGraphTranslate]

/-- Positioning the translated univariate polynomial among the graph
coordinates only renames its variable. -/
theorem scalarGraphTranslate_rename (root : E) (f : MvPolynomial Unit E) :
    scalarGraphTranslate (ι := ι) root (rename Sum.inl f) =
      rename Sum.inl ((MvPolynomial.uniqueAlgEquiv E Unit).symm
        (polynomialGaussShift root (MvPolynomial.uniqueAlgEquiv E Unit f))) := by
  let η := MvPolynomial.uniqueAlgEquiv E Unit
  let x := (rename (Sum.inl : Unit → Unit ⊕ ι) (R := E)).toRingHom
  let L := (scalarGraphTranslate (ι := ι) root).toRingHom.comp x
  let R := x.comp (η.symm.toRingHom.comp ((polynomialGaussShift root).comp η.toRingHom))
  have hC (a : E) : η (C a) = Polynomial.C a := MvPolynomial.eval₂_C _ _ _
  have hX : η (X ()) = Polynomial.X := MvPolynomial.eval₂_X _ _ _
  have hC' (a : E) : η.symm (Polynomial.C a) = C a := by rw [← hC, AlgEquiv.symm_apply_apply]
  have hX' : η.symm Polynomial.X = X () := by rw [← hX, AlgEquiv.symm_apply_apply]
  have hEq : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change scalarGraphTranslate root (rename Sum.inl (C a)) =
        rename Sum.inl (η.symm (polynomialGaussShift root (η (C a))))
      simp only [rename_C, hC, polynomialGaussShift_C, hC', scalarGraphTranslate, aeval_C,
        MvPolynomial.algebraMap_eq]
    · rintro ⟨⟩
      change scalarGraphTranslate root (rename Sum.inl (X ())) =
        rename Sum.inl (η.symm (polynomialGaussShift root (η (X ()))))
      simp only [rename_X, scalarGraphTranslate_X_inl, hX, polynomialGaussShift_X, map_add,
        hX', hC', rename_C]
  exact DFunLike.congr_fun hEq f

/-- Relabeling by an injection can introduce unused variables without changing
the weighted value on the source variables. -/
theorem weightedGauss_rename_injective (μ : AddValuation E (WithTop ℝ))
    (f : α → β) (hf : Function.Injective f) (w : (β →₀ ℕ) →+ ℝ) (q : MvPolynomial α E) :
    weightedGauss μ w (rename f q) =
      weightedGauss μ (w.comp (Finsupp.mapDomain.addMonoidHom f)) q := by
  classical
  rw [weightedGauss, support_rename_of_injective hf, Finset.inf_image, weightedGauss]
  apply Finset.inf_congr rfl
  intro m _
  change weightedTerm μ w (rename f q) (m.mapDomain f) =
    weightedTerm μ (w.comp (Finsupp.mapDomain.addMonoidHom f)) q m
  rw [weightedTerm, weightedTerm, coeff_rename_mapDomain f hf]
  rfl

/-- The univariate and multivariate readings at a single coordinate agree. -/
theorem weightedGauss_uniqueAlgEquiv (μ : AddValuation E (WithTop ℝ)) (h : ℝ)
    (f : MvPolynomial Unit E) :
    weightedGauss μ (gaussCosts (fun _ : Unit => h)) f =
      polynomialGaussVal μ h (MvPolynomial.uniqueAlgEquiv E Unit f) := by
  have hw (m : Unit →₀ ℕ) : gaussCosts (fun _ : Unit => h) m = (m () : ℝ) * h := by
    have hm : m = Finsupp.single () (m ()) := Finsupp.unique_single m
    conv_lhs => rw [hm]
    rw [gaussCosts_single, nsmul_eq_mul]
  have hb (a : WithTop ℝ) : a ≤ weightedGauss μ (gaussCosts (fun _ : Unit => h)) f ↔
      a ≤ polynomialGaussVal μ h (MvPolynomial.uniqueAlgEquiv E Unit f) := by
    rw [le_weightedGauss_iff, le_polynomialGaussVal_iff]
    simp only [weightedTerm, hw, coeff_uniqueAlgEquiv]
    constructor
    · intro hs n
      simpa only [Finsupp.single_eq_same] using hs (Finsupp.single () n)
    · intro hs m
      simpa only [← Finsupp.unique_single m] using hs (m ())
  exact le_antisymm ((hb _).mp le_rfl) ((hb _).mpr le_rfl)

/-- An origin-zero translated denominator has growing Gauss value regardless
of the costs on the separate anchors. -/
theorem weightedGauss_scalarGraphTranslate_den (μ : AddValuation E (WithTop ℝ))
    (root : E) (h : ℝ) (T : ι → ℝ) (f : MvPolynomial Unit E) :
    weightedGauss μ (gaussCosts (Sum.elim (fun _ : Unit => h) T))
      (scalarGraphTranslate root (rename Sum.inl f)) =
      polynomialGaussVal μ h
        (polynomialGaussShift root (MvPolynomial.uniqueAlgEquiv E Unit f)) := by
  rw [scalarGraphTranslate_rename, weightedGauss_rename_injective _ _ Sum.inl_injective,
    gaussCosts_comp_mapDomain_real]
  let p := polynomialGaussShift root (MvPolynomial.uniqueAlgEquiv E Unit f)
  change weightedGauss μ (gaussCosts (fun _ : Unit => h))
    ((MvPolynomial.uniqueAlgEquiv E Unit).symm p) = polynomialGaussVal μ h p
  rw [weightedGauss_uniqueAlgEquiv, AlgEquiv.apply_symm_apply]

end Counting
