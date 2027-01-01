module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import SchubertCounting.Paper.CountingResidueLocalFinite

/-! # A finite presentation at an isolated special-fiber point -/

@[expose] public section

namespace Counting

open IsLocalRing Polynomial
open scoped Polynomial

variable {R C : Type*} [CommRing R] [hLocal : IsLocalRing R] [IsDomain R] [CommRing C] [Algebra R C]
  [hFinite : Module.Finite R C]

include hLocal hFinite in
omit [IsDomain R] in
private theorem separate_finite_maximal_ideals (p : Ideal C) [p.IsPrime] :
    ∃ e : C, e ∉ p ∧ ∀ Q : Ideal C, Q.IsMaximal → Q ≠ p → e ∈ Q := by
  classical
  let m : PrimeSpectrum R := ⟨maximalIdeal R, inferInstance⟩
  let T := {Q : PrimeSpectrum C | Q.comap (algebraMap R C) = m ∧ Q.asIdeal ≠ p}
  have hfin : T.Finite :=
    (Algebra.QuasiFinite.finite_comap_preimage_singleton (R := R) (S := C) m).subset
      fun Q hQ => by simpa using hQ.1
  have hMax (Q : PrimeSpectrum C) (hQ : Q ∈ T) : Q.asIdeal.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R)
    change (Q.comap (algebraMap R C)).asIdeal.IsMaximal
    rw [hQ.1]
    infer_instance
  suffices ∃ e : C, e ∉ p ∧ ∀ Q ∈ T, e ∈ Q.asIdeal by
    obtain ⟨e, hep, he⟩ := this
    refine ⟨e, hep, fun Q hQ hne => he ⟨Q, hQ.isPrime⟩ ⟨?_, hne⟩⟩
    let _ := hQ
    exact PrimeSpectrum.ext <| IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) Q)
  have hSelect (Q : PrimeSpectrum C) (hQ : Q ∈ T) : ∃ a ∈ Q.asIdeal, a ∉ p := by
    by_contra! h
    exact hQ.2 ((hMax Q hQ).eq_of_le (Ideal.IsPrime.ne_top inferInstance) h)
  have hAux (U : Set (PrimeSpectrum C)) (hU : U.Finite)
      (hChoose : ∀ q ∈ U, ∃ a ∈ q.asIdeal, a ∉ p) :
      ∃ e : C, e ∉ p ∧ ∀ Q ∈ U, e ∈ Q.asIdeal := by
    induction U, hU using Set.Finite.induction_on with
    | empty => exact ⟨1, p.one_notMem, by simp⟩
    | @insert Q σ _ _ ih =>
      obtain ⟨a, ha, hap⟩ := hChoose Q (Set.mem_insert _ _)
      obtain ⟨b, hbp, hb⟩ := ih fun q hq => hChoose q (Set.mem_insert_of_mem _ hq)
      refine ⟨a * b, (inferInstance : p.IsPrime).mul_notMem hap hbp, fun q hq => ?_⟩
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact q.asIdeal.mul_mem_right b ha
      · exact q.asIdeal.mul_mem_left a (hb q hq)
  exact hAux T hfin hSelect

private theorem finite_atPrime_away (split : ∀ f : R[X], f.Monic → f.Splits)
    (p : Ideal C) [p.IsPrime] (hp : maximalIdeal R ≤ p.comap (algebraMap R C)) :
    ∃ z : C, z ∉ p ∧ IsLocalization.Away z (Localization.AtPrime p) := by
  obtain ⟨e, he, hsep⟩ := separate_finite_maximal_ideals (R := R) p
  let L := Localization.AtPrime p
  let φ := algebraMap C L
  have hunit (a : C) (ha : a ∉ p) : IsUnit (φ a) :=
    IsLocalization.map_units (M := p.primeCompl) L ⟨a, ha⟩
  obtain ⟨b, hb⟩ := inverse_in_integral_image split p hp φ hunit he
  let t := 1 - e * b
  have ht : φ t = φ 0 := by simp [t, hb]
  obtain ⟨z, hz⟩ := IsLocalization.exists_of_eq (M := p.primeCompl) ht
  have hzt : (z : C) * t = 0 := by simpa using hz
  let Lz := Localization.Away (z : C)
  have hZall (a : C) (ha : a ∈ p.primeCompl) : IsUnit (algebraMap C Lz a) := by
    by_contra h
    let J := Ideal.span ({algebraMap C Lz a} : Set Lz)
    have hJ : J ≠ ⊤ := fun H => h (Ideal.span_singleton_eq_top.mp H)
    obtain ⟨P, hP, hJP⟩ := J.exists_le_maximal hJ
    let _ := hP
    let Q := P.comap (algebraMap C Lz)
    have hQ : Q.IsPrime := inferInstance
    have hzQ : (z : C) ∉ Q := by
      intro H
      exact hP.ne_top (P.eq_top_of_isUnit_mem H (IsLocalization.Away.algebraMap_isUnit (z : C)))
    have htQ : t ∈ Q := (hQ.mem_or_mem (hzt ▸ Q.zero_mem)).resolve_left hzQ
    obtain ⟨P₀, hP₀, hQP₀⟩ := Q.exists_le_maximal hQ.ne_top
    have hEq : P₀ = p := by
      by_contra hne
      have hOne : (1 : C) ∈ P₀ := by
        have hAdd := P₀.add_mem (hQP₀ htQ) (P₀.mul_mem_right b (hsep P₀ hP₀ hne))
        simpa [t] using hAdd
      exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ hOne isUnit_one)
    have haQ : a ∈ Q := hJP (Ideal.subset_span (Set.mem_singleton _))
    exact ha (hEq ▸ hQP₀ haQ)
  let _ : IsLocalization p.primeCompl Lz :=
    IsLocalization.of_le (M := Submonoid.powers (z : C)) p.primeCompl
      (Submonoid.powers_le.mpr z.property) hZall
  exact ⟨z, z.property, IsLocalization.isLocalization_of_algEquiv _
    (IsLocalization.algEquiv p.primeCompl Lz L)⟩

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- At an isolated point of the residue fiber, localization of a finitely presented
valuation-ring algebra can be expressed by inverting a single element. -/
theorem valuation_exists_away_atPrime {B : Type*} [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (p : Ideal B) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : maximalIdeal O ≤ p.comap (algebraMap O B)) :
    ∃ z : B, z ∉ p ∧ IsLocalization.Away z (Localization.AtPrime p) := by
  obtain ⟨A, hA, s, hs, hAway⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := O) p
  let _ : Module.Finite O A := ⟨(Submodule.fg_top _).mpr hA⟩
  let q := p.comap A.val.toRingHom
  let _ : q.IsPrime := inferInstance
  have hq : maximalIdeal O ≤ q.comap (algebraMap O A) := hp
  obtain ⟨r, hr, hAwayA⟩ := finite_atPrime_away (valuation_monic_splits v) q hq
  let w := r * s
  have hw : w ∉ q := (inferInstance : q.IsPrime).mul_notMem hr hs
  let MA := Localization.AtPrime q
  let MB := Localization.AtPrime p
  let _ : IsLocalization.Away r MA := hAwayA
  let _ : IsLocalization.Away w MA := by
    apply IsLocalization.Away.mk w
    · exact IsLocalization.map_units (M := q.primeCompl) MA ⟨w, hw⟩
    · intro x
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj r x
      refine ⟨n, a * s ^ n, ?_⟩
      simp only [w, mul_pow, map_mul, map_pow]
      rw [← mul_assoc, h]
    · intro a b h
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq r h
      refine ⟨n, ?_⟩
      simp only [w, mul_pow]
      rw [mul_comm (r ^ n) (s ^ n), mul_assoc, hn, ← mul_assoc]
  let LA := Localization.Away w
  let LB := Localization.Away (w : B)
  let f := Localization.awayMap A.val.toRingHom w
  have hf : Function.Bijective f :=
    Localization.awayMap_bijective_of_dvd _ (dvd_mul_left s r) hAway
  let eqA := IsLocalization.algEquiv (Submonoid.powers w) LA MA
  let _ : IsLocalization q.primeCompl LA := IsLocalization.isLocalization_of_algEquiv _ eqA.symm
  have hSurjA : Function.Surjective (algebraMap A LA) := by
    intro x
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj q.primeCompl x
    let φ : A →+* LA := algebraMap A LA
    have hUnit (d : A) (hd : d ∉ q) : IsUnit (φ d) :=
      IsLocalization.map_units (M := q.primeCompl) LA ⟨d, hd⟩
    obtain ⟨c, hc⟩ := inverse_in_integral_image (L := LA)
      (valuation_monic_splits v) q hq φ hUnit
      (a := b) b.property
    change (algebraMap A LA) ((b : A) * c) = 1 at hc
    refine ⟨a * c, ?_⟩
    rw [map_mul, ← hx, mul_assoc, ← map_mul, hc, mul_one]
  let ψ : LB →+* MB := IsLocalization.Away.lift (w : B)
    (IsLocalization.map_units (M := p.primeCompl) MB ⟨(w : B), hw⟩)
  have hCompat (a : A) : f (algebraMap A LA a) = algebraMap B LB (a : B) := by
    exact IsLocalization.map_eq (Q := Localization.Away (A.val.toRingHom w))
      (S := Localization.Away w) (g := A.val.toRingHom) _ a
  have hUnitB (b : B) (hb : b ∈ p.primeCompl) : IsUnit (algebraMap B LB b) := by
    obtain ⟨y, hy⟩ := hf.2 (algebraMap B LB b)
    obtain ⟨a, rfl⟩ := hSurjA y
    rw [hCompat] at hy
    have hEq := congrArg ψ hy
    simp only [ψ, IsLocalization.Away.lift_eq] at hEq
    have ha : a ∉ q :=
      (IsLocalization.AtPrime.isUnit_to_map_iff MB p (a : B)).mp
        (hEq.symm ▸ IsLocalization.map_units MB ⟨b, hb⟩)
    rw [← hy, ← hCompat]
    exact (IsLocalization.map_units (M := q.primeCompl) LA ⟨a, ha⟩).map f
  let _ : IsLocalization p.primeCompl LB :=
    IsLocalization.of_le (M := Submonoid.powers (w : B)) p.primeCompl
      (Submonoid.powers_le.mpr hw) hUnitB
  exact ⟨w, hw, IsLocalization.isLocalization_of_algEquiv _
    (IsLocalization.algEquiv p.primeCompl LB MB)⟩

/-- An isolated special-fiber localization of a finitely presented algebra over the
valuation ring is finitely presented as a module over that ring. -/
theorem valuationLocalization_finitePresentation {B : Type*} [CommRing B] [Algebra O B]
    [Algebra.FinitePresentation O B] (p : Ideal B) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : maximalIdeal O ≤ p.comap (algebraMap O B)) :
    Module.FinitePresentation O (Localization.AtPrime p) := by
  obtain ⟨z, -, hz⟩ := valuation_exists_away_atPrime v p hp
  let _ : IsLocalization.Away z (Localization.AtPrime p) := hz
  let _ : Module.Finite O (Localization.AtPrime p) := valuation_localization_finite v p hp
  let _ : Algebra.FinitePresentation O (Localization.AtPrime p) :=
    Algebra.FinitePresentation.of_isLocalizationAway z
  exact Module.FinitePresentation.of_finite_of_finitePresentation _ _

end Counting
