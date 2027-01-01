module

public import SchubertCounting.SeriesFields.ValueIndependence
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.Polynomial.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Transfer from `𝔽` to `ℂ`

`IterPuiseux b` is an algebraically closed field of characteristic zero and of the cardinality
of the continuum. Over any countable subfield `k₀ ⊆ ℂ` both `IterPuiseux b` and `ℂ` have
transcendence bases of the same cardinality, so there is a field isomorphism `IterPuiseux b ≅ ℂ`
fixing `k₀` (`IsAlgClosed.equivOfTranscendenceBasis`, constructed over `k₀`). Combined with the
algebraic independence of elements with `ℚ`-independent values, this transfers statements about
general points over `k₀` from `ℂ` to `IterPuiseux b`.
-/

@[expose] public section

namespace SeriesFields

namespace IterPuiseux

open Cardinal MvPolynomial

/-- `IterPuiseux n` has at most the cardinality of the continuum. -/
theorem mk_le_continuum : ∀ n : ℕ, #(IterPuiseux n) ≤ 𝔠
  | 0 => by rw [Cardinal.mk_congr equivZero.toEquiv, mk_complex]
  | n + 1 => by
    have hinj : Function.Injective fun f : IterPuiseux (n + 1) => (toHahn n f).coeff :=
      fun f g h => toHahn_injective n (HahnSeries.coeff_injective h)
    calc #(IterPuiseux (n + 1)) ≤ #(ℚ → IterPuiseux n) := Cardinal.mk_le_of_injective hinj
      _ = #(IterPuiseux n) ^ #ℚ := (power_def _ _).symm
      _ ≤ 𝔠 ^ ℵ₀ := by
        rw [Cardinal.mkRat]; exact power_le_power_right (mk_le_continuum n)
      _ = 𝔠 := continuum_power_aleph0

/-- `IterPuiseux n` has the cardinality of the continuum. -/
theorem mk_eq_continuum (n : ℕ) : #(IterPuiseux n) = 𝔠 := by
  refine le_antisymm (mk_le_continuum n) ?_
  rw [← mk_complex]
  exact Cardinal.mk_le_of_injective (algebraMap ℂ (IterPuiseux n)).injective

/-- **The transfer isomorphism**: for a countable subfield `k₀ ⊆ ℂ` there is a field
isomorphism `IterPuiseux b ≅ ℂ` that fixes `k₀`. -/
theorem exists_ringEquiv_fix (b : ℕ) (k₀ : Subfield ℂ) (hk₀ : Countable k₀) :
    ∃ φ : IterPuiseux b ≃+* ℂ, ∀ z ∈ k₀, φ (algebraMap ℂ (IterPuiseux b) z) = z := by
  have : FaithfulSMul k₀ (IterPuiseux b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul k₀ ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₀ (IterPuiseux b)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k₀ ℂ
  have hk : #k₀ ≤ ℵ₀ := mk_le_aleph0
  have hst : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hk
        (by rw [mk_eq_continuum]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hk
        (by rw [mk_complex]; exact aleph0_lt_continuum), mk_eq_continuum, mk_complex]
  obtain ⟨e⟩ := Cardinal.eq.1 hst
  let e₀ : Algebra.adjoin k₀ (Set.range ((↑) : s → IterPuiseux b)) ≃ₐ[k₀]
      Algebra.adjoin k₀ (Set.range ((↑) : t → ℂ)) :=
    hs.1.aevalEquiv.symm.trans ((renameEquiv k₀ e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv (IterPuiseux b) ℂ e₀.toRingEquiv, fun z hz => ?_⟩
  have h1 : algebraMap ℂ (IterPuiseux b) z = algebraMap (Algebra.adjoin k₀
      (Set.range ((↑) : s → IterPuiseux b))) (IterPuiseux b) (algebraMap k₀ _ ⟨z, hz⟩) := rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  rfl

/-- **Transfer of general points**: for a countable subfield `k₀ ⊆ ℂ` and nonzero
elements `T e` of `IterPuiseux b` with `ℚ`-linearly independent values, there is a field
isomorphism `φ : IterPuiseux b ≅ ℂ` fixing `k₀` such that the images `φ (T e)` are
algebraically independent over `k₀`. -/
theorem transfer (b : ℕ) (k₀ : Subfield ℂ) (hk₀ : Countable k₀) {ι : Type}
    (T : ι → IterPuiseux b) (hT : ∀ e, T e ≠ 0)
    (hlin : LinearIndependent ℚ fun e => valVec b (T e)) :
    ∃ φ : IterPuiseux b ≃+* ℂ, (∀ z ∈ k₀, φ (algebraMap ℂ (IterPuiseux b) z) = z) ∧
      ∀ P : MvPolynomial ι k₀, P ≠ 0 → MvPolynomial.eval₂ k₀.subtype (φ ∘ T) P ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_fix b k₀ hk₀
  refine ⟨φ, hφ, fun P hP => ?_⟩
  have hcomp : (φ : IterPuiseux b →+* ℂ).comp ((algebraMap ℂ (IterPuiseux b)).comp k₀.subtype) =
      k₀.subtype := RingHom.ext fun z => hφ z z.2
  have heval : MvPolynomial.eval₂ k₀.subtype (φ ∘ T) P =
      φ (aeval T (P.map k₀.subtype)) := by
    rw [aeval_def, eval₂_map]
    change _ = (φ : IterPuiseux b →+* ℂ) _
    rw [eval₂_comp_left, hcomp]
    rfl
  rw [heval, map_ne_zero_iff _ φ.injective]
  have hind := algebraicIndependent_of_valVec b T hT hlin
  intro h0
  apply hP
  apply map_injective k₀.subtype Subtype.val_injective
  rw [map_zero]
  exact hind (by rw [h0, map_zero])

end IterPuiseux

end SeriesFields
