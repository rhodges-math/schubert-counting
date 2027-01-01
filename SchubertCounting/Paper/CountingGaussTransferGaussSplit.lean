module

public import SchubertCounting.Paper.CountingGaussTransferFraction
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Real.Basic

/-! # Moving variables into a valued coefficient field -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {K E α β : Type*} [Field K] [Field E]

/-- The monomial weight restricted to the remaining coordinates. -/
noncomputable def splitWeightLeft (w : ((α ⊕ β) →₀ ℕ) →+ ℝ) : (α →₀ ℕ) →+ ℝ :=
  w.comp (Finsupp.mapDomain.addMonoidHom Sum.inl)

/-- The monomial weight restricted to the coordinates in the coefficient field. -/
noncomputable def splitWeightRight (w : ((α ⊕ β) →₀ ℕ) →+ ℝ) : (β →₀ ℕ) →+ ℝ :=
  w.comp (Finsupp.mapDomain.addMonoidHom Sum.inr)

/-- The weight of a monomial on `α ⊕ β` is the sum of the weights of its two parts. -/
theorem splitWeight_sumElim (w : ((α ⊕ β) →₀ ℕ) →+ ℝ) (d : α →₀ ℕ) (e : β →₀ ℕ) :
    w (d.sumElim e) = splitWeightLeft w d + splitWeightRight w e := by
  rw [Finsupp.sumElim_eq_add, map_add]
  rfl

/-- The left restricted weight of a single variable power. -/
@[simp] theorem splitWeightLeft_single (w : ((α ⊕ β) →₀ ℕ) →+ ℝ) (a : α) (m : ℕ) :
    splitWeightLeft w (Finsupp.single a m) = w (Finsupp.single (Sum.inl a) m) := by
  change w ((Finsupp.single a m).mapDomain Sum.inl) = _
  rw [Finsupp.mapDomain_single]

/-- The right restricted weight of a single variable power. -/
@[simp] theorem splitWeightRight_single (w : ((α ⊕ β) →₀ ℕ) →+ ℝ) (b : β) (m : ℕ) :
    splitWeightRight w (Finsupp.single b m) = w (Finsupp.single (Sum.inr b) m) := by
  change w ((Finsupp.single b m).mapDomain Sum.inr) = _
  rw [Finsupp.mapDomain_single]

/-- A nested coefficient corresponds to the combined exponent. -/
theorem coeff_coeff_sumRingEquiv (f : MvPolynomial (α ⊕ β) K)
    (d : α →₀ ℕ) (e : β →₀ ℕ) :
    ((MvPolynomial.sumRingEquiv K α β f).coeff d).coeff e = f.coeff (d.sumElim e) := by
  let i : ((α ⊕ β) →₀ ℕ) ≃+ ((α →₀ ℕ) × (β →₀ ℕ)) := Finsupp.sumFinsuppAddEquivProdFinsupp
  change ((AddMonoidAlgebra.mapDomainRingEquiv K i f).coeff.curry d) e =
    f.coeff (d.sumElim e)
  rw [Finsupp.curry_apply, AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  rfl

/-- Passing the second set of variables to a valued coefficient field preserves
the Gauss value at every polynomial in the original variables. -/
theorem weightedGauss_split (ν : AddValuation K (WithTop ℝ)) (μ : AddValuation E (WithTop ℝ))
    (w : ((α ⊕ β) →₀ ℕ) →+ ℝ) (φ : MvPolynomial β K →+* E)
    (hφ : ∀ f, μ (φ f) = weightedGauss ν (splitWeightRight w) f)
    (f : MvPolynomial (α ⊕ β) K) :
    weightedGauss μ (splitWeightLeft w) ((MvPolynomial.sumRingEquiv K α β f).map φ) =
      weightedGauss ν w f := by
  let q := MvPolynomial.sumRingEquiv K α β f
  have hTerm (d : α →₀ ℕ) (e : β →₀ ℕ) :
      weightedTerm ν (splitWeightRight w) (q.coeff d) e + ↑(splitWeightLeft w d) =
        weightedTerm ν w f (d.sumElim e) := by
    rw [weightedTerm, weightedTerm, splitWeight_sumElim, WithTop.coe_add,
      coeff_coeff_sumRingEquiv]
    ac_rfl
  have hLower (a : WithTop ℝ) :
      a ≤ weightedGauss μ (splitWeightLeft w) (q.map φ) ↔ a ≤ weightedGauss ν w f := by
    rw [le_weightedGauss_iff, le_weightedGauss_iff]
    have hCoeff (d : α →₀ ℕ) : weightedTerm μ (splitWeightLeft w) (q.map φ) d =
        weightedGauss ν (splitWeightRight w) (q.coeff d) + ↑(splitWeightLeft w d) := by
      rw [weightedTerm, MvPolynomial.coeff_map, hφ]
    simp only [hCoeff]
    constructor
    · intro h m
      let i : ((α ⊕ β) →₀ ℕ) ≃+ ((α →₀ ℕ) × (β →₀ ℕ)) :=
        Finsupp.sumFinsuppAddEquivProdFinsupp
      obtain ⟨⟨d, e⟩, rfl⟩ := i.symm.surjective m
      change a ≤ weightedTerm ν w f (d.sumElim e)
      rw [← hTerm]
      exact (h d).trans (add_le_add (weightedGauss_le_term _ _ _ _) le_rfl)
    · intro h d
      by_cases he : q.coeff d = 0
      · simp [he]
      obtain ⟨e, _, he⟩ := exists_weightedGauss_eq ν (splitWeightRight w) he
      rw [he, hTerm]
      exact h _
  exact le_antisymm ((hLower _).mp le_rfl) ((hLower _).mpr le_rfl)

/-- Relabeling variables and pulling back their monomial weights preserves Gauss values. -/
theorem weightedGauss_rename_equiv (ν : AddValuation K (WithTop ℝ))
    (i : α ≃ β) (w : (β →₀ ℕ) →+ ℝ) (f : MvPolynomial α K) :
    weightedGauss ν w (rename i f) =
      weightedGauss ν (w.comp (Finsupp.mapDomain.addMonoidHom i)) f := by
  have hTerm (d : α →₀ ℕ) :
      weightedTerm ν w (rename i f) (d.mapDomain i) =
        weightedTerm ν (w.comp (Finsupp.mapDomain.addMonoidHom i)) f d := by
    rw [weightedTerm, coeff_rename_mapDomain _ i.injective, weightedTerm]
    rfl
  apply le_antisymm
  · refine (le_weightedGauss_iff _ _).mpr fun d => ?_
    rw [← hTerm]
    exact weightedGauss_le_term _ _ _ _
  · refine (le_weightedGauss_iff _ _).mpr fun d => ?_
    obtain ⟨m, hm⟩ := (Finsupp.domCongr (M := ℕ) i).surjective d
    have hm' : m.mapDomain i = d := (Finsupp.equivMapDomain_eq_mapDomain i m).symm.trans hm
    rw [← hm', hTerm]
    exact weightedGauss_le_term _ _ _ _

end Counting
