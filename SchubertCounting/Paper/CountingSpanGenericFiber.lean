module

public import SchubertCounting.Paper.CountingGenericCount
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.GroupTheory.MonoidLocalization.Cardinality
import all Mathlib.Data.Finsupp.Defs

/-! # The geometric generic fiber over the rational field of target entries -/

@[expose] public section

namespace Counting

open Cardinal Matrix MvPolynomial BruhatIntervals.TypeA SchubertIntersections

/-- The rational function field in the entries on and below the target diagonal. -/
abbrev GenericTargetField (n : ℕ) := FractionRing (MvPolynomial (LowerPos n) ℂ)

/-- The coefficient field of the geometric generic fiber. -/
abbrev GenericTargetClosure (n : ℕ) := AlgebraicClosure (GenericTargetField n)

/-- The injection of the target polynomial ring into the geometric generic field. -/
noncomputable def genericTargetPolynomialMap (n : ℕ) :
    MvPolynomial (LowerPos n) ℂ →+* GenericTargetClosure n :=
  (algebraMap (GenericTargetField n) (GenericTargetClosure n)).comp
    (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n))

/-- The generic polynomial map is injective. -/
theorem genericTargetPolynomialMap_injective (n : ℕ) :
    Function.Injective (genericTargetPolynomialMap n) :=
  (algebraMap (GenericTargetField n) (GenericTargetClosure n)).injective.comp
    (IsFractionRing.injective (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n))

/-- The lower entries of the geometric generic target are the separate coordinate variables. -/
noncomputable def geometricGenericTarget (n : ℕ) :
    Matrix (Fin n) (Fin n) (GenericTargetClosure n) :=
  fun i j => if h : j ≤ i then genericTargetPolynomialMap n (X (LowerPos.mk i j h)) else 0

/-- Evaluating a generic target entry at a lower position gives the corresponding variable. -/
theorem geometricGenericTarget_apply {n : ℕ} (e : LowerPos n) :
    geometricGenericTarget n e.row e.col = genericTargetPolynomialMap n (X e) := by
  rw [geometricGenericTarget, dite_eq_left e.col_le_row]
  rfl

/-- The rational field of finitely many target variables has cardinality continuum. -/
theorem genericTargetField_card (n : ℕ) : #(GenericTargetField n) = 𝔠 := by
  have hσ : #(LowerPos n) ≤ ℵ₀ := mk_le_aleph0
  rw [GenericTargetField, Cardinal.mk_fractionRing]
  refine le_antisymm (MvPolynomial.cardinalMk_le_max.trans ?_) ?_
  · rw [mk_complex]
    exact sup_le (sup_le le_rfl (hσ.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le
  · rw [← mk_complex]
    exact mk_le_of_injective (MvPolynomial.C_injective (σ := LowerPos n) (R := ℂ))

/-- Passing to the algebraic closure preserves the cardinality continuum. -/
theorem genericTargetClosure_card (n : ℕ) : #(GenericTargetClosure n) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have h := Algebra.IsAlgebraic.cardinalMk_le_max (GenericTargetField n) (GenericTargetClosure n)
    rwa [genericTargetField_card, max_eq_left aleph0_lt_continuum.le] at h
  · rw [← genericTargetField_card n]
    exact mk_le_of_injective (algebraMap (GenericTargetField n) (GenericTargetClosure n)).injective

/-- An algebraically closed field of cardinality continuum containing the complex numbers is
isomorphic to the complex numbers over any prescribed countable subfield. -/
private theorem genericFiber_equiv_fix {K : Type} [Field K] [IsAlgClosed K]
    (j : ℂ →+* K) (hK : #K = 𝔠) (k₀ : Subfield ℂ) (hk₀ : Countable k₀) :
    ∃ φ : K ≃+* ℂ, ∀ z : k₀, φ (j z) = z := by
  let : Algebra k₀ K := (j.comp k₀.subtype).toAlgebra
  have : FaithfulSMul k₀ K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul k₀ ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₀ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k₀ ℂ
  have hk : #k₀ ≤ ℵ₀ := mk_le_aleph0
  have hst : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hk
        (by rw [hK]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hk
        (by rw [mk_complex]; exact aleph0_lt_continuum), hK, mk_complex]
  obtain ⟨e⟩ := Cardinal.eq.1 hst
  let e₀ : Algebra.adjoin k₀ (Set.range ((↑) : s → K)) ≃ₐ[k₀]
      Algebra.adjoin k₀ (Set.range ((↑) : t → ℂ)) :=
    hs.1.aevalEquiv.symm.trans ((renameEquiv k₀ e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv K ℂ e₀.toRingEquiv, fun z => ?_⟩
  have h₁ : j z = algebraMap (Algebra.adjoin k₀ (Set.range ((↑) : s → K))) K
      (algebraMap k₀ _ z) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  rfl

/-- The total number of pairs of flags in the geometric generic fiber is the Schubert
coefficient. This count is independent of the chosen valuation. -/
theorem geometricGenericTarget_count {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    SolutionClasses (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
      (geometricGenericTarget n) (schubertCoefficient u v w) := by
  obtain ⟨k₀, hk₀, hc⟩ := complexGeneralCount u v w hbal
  let j : ℂ →+* GenericTargetClosure n := (genericTargetPolynomialMap n).comp MvPolynomial.C
  obtain ⟨φ, hφ⟩ := genericFiber_equiv_fix j (genericTargetClosure_card n) k₀ hk₀
  let E := (φ : GenericTargetClosure n →+* ℂ).comp (genericTargetPolynomialMap n)
  have hC : E.comp (MvPolynomial.C.comp k₀.subtype) = k₀.subtype :=
    RingHom.ext hφ
  have hG (i : LowerPos n) :
      ((geometricGenericTarget n).map φ) i.row i.col = E (X i) := by
    rw [Matrix.map_apply, geometricGenericTarget_apply]
    rfl
  have hI : AlgebraicIndependent k₀ (fun e : LowerPos n =>
      ((geometricGenericTarget n).map φ) e.row e.col) := by
    simp only [hG]
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro P hP
    have he : MvPolynomial.eval₂ k₀.subtype (fun e => E (X e)) P =
        E (P.map k₀.subtype) := by
      conv_rhs => rw [← eval₂_eta (P.map k₀.subtype)]
      rw [eval₂_map, eval₂_comp_left, hC]
      rfl
    change MvPolynomial.eval₂ k₀.subtype (fun e => E (X e)) P = 0 at hP
    rw [he] at hP
    exact (map_injective k₀.subtype Subtype.val_injective)
      ((φ.injective.comp (genericTargetPolynomialMap_injective n)) (hP.trans (map_zero E).symm))
  have hL : ∀ i j, i < j → ((geometricGenericTarget n).map φ) i j = 0 := by
    intro i j hij
    simp [geometricGenericTarget, not_le_of_gt hij]
  have h := solutionClasses_map φ.symm (hc _ hL hI)
  rwa [map_symm_map] at h

end Counting
