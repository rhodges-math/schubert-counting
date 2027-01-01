module

public import SchubertCounting.Paper.CountingResidueIsolatedRegular
public import SchubertCounting.Paper.CountingResiduePolynomialLocal
public import SchubertCounting.Paper.CountingResidueLiftRegular
public import SchubertCounting.Paper.CountingResidueSpecialK

/-! # Multiplicity-preserving lifting at an isolated polynomial zero -/

@[expose] public section

namespace Counting

open IsLocalRing MvPolynomial RingTheory.Sequence TensorProduct

private theorem quasiFiniteAt_of_isolated_special
    (R B : Type*) [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] (q : PrimeSpectrum (B ⧸ specialFiberIdeal R B))
    (hq : IsOpen {q}) :
    Algebra.QuasiFiniteAt R (q.asIdeal.comap (Ideal.Quotient.mk (specialFiberIdeal R B))) := by
  let J := specialFiberIdeal R B
  let Q := B ⧸ J
  let φ := Ideal.Quotient.mk J
  let m : PrimeSpectrum R := ⟨maximalIdeal R, inferInstance⟩
  let P := q.comap φ
  have hIff (x : PrimeSpectrum B) :
      x.comap (algebraMap R B) = m ↔ J ≤ x.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    constructor
    · intro e
      exact le_of_eq (congrArg PrimeSpectrum.asIdeal e).symm
    · intro h
      exact PrimeSpectrum.ext ((maximalIdeal.isMaximal R).eq_of_le
        (x.comap (algebraMap R B)).isPrime.ne_top h).symm
  have hP : J ≤ P.asIdeal := by
    intro x hx
    change φ x ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.asIdeal.zero_mem
  have hRange : Set.range (PrimeSpectrum.comap φ) =
      PrimeSpectrum.comap (algebraMap R B) ⁻¹' {P.comap (algebraMap R B)} := by
    rw [(hIff P).mpr hP, range_comap_of_surjective Q φ Ideal.Quotient.mk_surjective]
    ext x
    change x ∈ PrimeSpectrum.zeroLocus (RingHom.ker φ : Set B) ↔ x.comap (algebraMap R B) = m
    rw [show RingHom.ker φ = J from Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    exact (hIff x).symm
  let e := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective Q φ
    Ideal.Quotient.mk_surjective).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
  have he : e q = ⟨P, rfl⟩ := Subtype.ext rfl
  have hOpen := e.isOpenMap _ hq
  rw [Set.image_singleton, he] at hOpen
  exact Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber P hOpen

section Polynomial

variable (R : Type*) [CommRing R] [IsLocalRing R] {d : ℕ}
local notation "κ" => ResidueField R
local notation "σ" => Fin d
local notation "P" => MvPolynomial σ R
local notation "P₀" => MvPolynomial σ κ
local notation "A(" f ")" => (P ⧸ Ideal.ofList (List.ofFn f))
local notation "A₀(" f ")" => (P₀ ⧸ Ideal.ofList (List.ofFn f))
local notation "red(" f ")" => (fun i => polynomialResidue R (f i))

/-- The special fiber of the square polynomial system is its coefficient reduction. -/
noncomputable def polynomialSystemSpecialEquivOfFn (f : σ → P) :
    (A(f) ⧸ specialFiberIdeal R A(f)) ≃ₐ[R] A₀(red(f)) := by
  let e := polynomialSystemSpecialEquiv R (List.ofFn f)
  have h : (List.ofFn f).map (polynomialResidue R) = List.ofFn red(f) := List.map_ofFn
  exact e.trans (Ideal.quotientEquivAlgOfEq R (congrArg Ideal.ofList h))

/-- The special-fiber equivalence on the class of a polynomial reduces its coefficients. -/
theorem polynomialSystemSpecialEquivOfFn_mk (f : σ → P) (h : P) :
    polynomialSystemSpecialEquivOfFn R f (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ h)) =
      Ideal.Quotient.mk _ (polynomialResidue R h) := by
  have hList : (List.ofFn f).map (polynomialResidue R) = List.ofFn red(f) := List.map_ofFn
  change Ideal.quotientEquivAlgOfEq R (congrArg Ideal.ofList hList)
    (polynomialSystemSpecialEquiv R (List.ofFn f)
    (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ h))) = _
  rw [polynomialSystemSpecialEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- Evaluation at a residual zero, regarded as a point of the integral equation algebra. -/
noncomputable def polynomialSystemResiduePoint (f : σ → P) (t : σ → κ)
    (ht : ∀ i, aeval t (polynomialResidue R (f i)) = 0) : A(f) →ₐ[R] κ := by
  let e := polynomialSystemSpecialEquivOfFn R f
  let Q := (polynomialSystemPoint red(f) t ht).restrictScalars R
  exact Q.comp (e.toAlgHom.comp (Ideal.Quotient.mkₐ R (specialFiberIdeal R A(f))))

/-- The residue point sends the class of a polynomial `h` to the value at `t` of the reduction
of `h`. -/
theorem polynomialSystemResiduePoint_mk (f : σ → P) (t : σ → κ)
    (ht : ∀ i, aeval t (polynomialResidue R (f i)) = 0) (h : P) :
    polynomialSystemResiduePoint R f t ht (Ideal.Quotient.mk _ h) =
      aeval t (polynomialResidue R h) := by
  change polynomialSystemPoint red(f) t ht (polynomialSystemSpecialEquivOfFn R f
    (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ h))) = _
  rw [polynomialSystemSpecialEquivOfFn_mk, polynomialSystemPoint_mk]

/-- Integral solutions with prescribed coordinatewise reduction. -/
def PolynomialResidueTuples (f : σ → P) (t : σ → κ) :=
  {x : σ → R // (∀ i, aeval x (f i) = 0) ∧ (∀ i, residue R (x i) = t i)}

/-- Fixing the reduction prime agrees with fixing the coordinates of a residual zero. -/
noncomputable def polynomialResidueTuplesEquiv (f : σ → P) (t : σ → κ)
    (ht : ∀ i, aeval t (polynomialResidue R (f i)) = 0) :
    ResiduePoints R (RingHom.ker (polynomialSystemResiduePoint R f t ht).toRingHom) ≃
      PolynomialResidueTuples R f t := by
  let g := polynomialSystemResiduePoint R f t ht
  let I := Ideal.ofList (List.ofFn f)
  let e := polynomialSystemPointsEquiv (S := R) f
  have hX (i : σ) : g (Ideal.Quotient.mk I (X i)) = t i := by
    rw [polynomialSystemResiduePoint_mk, polynomialResidue, mapAlgHom_apply, map_X, aeval_X]
  have hRed (x : A(f) →ₐ[R] R) :
      (residue R).comp x.toRingHom = g.toRingHom ↔ ∀ i, residue R ((e x).val i) = t i := by
    constructor
    · intro h i
      exact (DFunLike.congr_fun h (Ideal.Quotient.mk I (X i))).trans (hX i)
    · intro h
      have he : ((Algebra.ofId R κ).comp x).comp (Ideal.Quotient.mkₐ R I) =
          g.comp (Ideal.Quotient.mkₐ R I) := by
        apply MvPolynomial.algHom_ext
        intro i
        exact (h i).trans (hX i).symm
      apply RingHom.ext
      intro b
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact DFunLike.congr_fun he p
  have E : {f : A(f) →ₐ[R] R // (residue R).comp f.toRingHom = g.toRingHom} ≃
      {x : {x : σ → R // ∀ i, aeval x (f i) = 0} // ∀ i, residue R (x.val i) = t i} :=
    Equiv.subtypeEquiv e hRed
  refine (residueKernelPointsEquiv R g).trans (E.trans ?_)
  exact ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
    fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩, fun _ => rfl, fun _ => rfl⟩

private theorem polynomialSystemSpecialLength_eq (f : σ → P) (q : PrimeSpectrum A₀(red(f)))
    (hp : specialFiberIdeal R A(f) ≤
      q.asIdeal.comap
        ((polynomialSystemSpecialEquivOfFn R f).toRingHom.comp (Ideal.Quotient.mk _))) :
    specialFiberLengthAt R _ hp = Module.finrank κ (Localization.AtPrime q.asIdeal) := by
  let B := A(f)
  let J := specialFiberIdeal R B
  let Q := B ⧸ J
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : IsScalarTower R κ Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := polynomialSystemSpecialEquivOfFn R f
  let q' := q.comap e.toRingHom
  let p := q'.asIdeal.comap (Ideal.Quotient.mk J)
  let q'' : PrimeSpectrum Q := ⟨specialFiberPrime R p, specialFiberPrime_isPrime R p hp⟩
  have hSpec : q'' = q' := PrimeSpectrum.ext
    (Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective q'.asIdeal)
  let _ : q''.asIdeal.IsPrime := q''.isPrime
  change Module.finrank κ (Localization.AtPrime q''.asIdeal) = _
  refine (congrArg (fun x : PrimeSpectrum Q => Module.finrank κ (Localization.AtPrime x.asIdeal))
    hSpec).trans ?_
  let eκ : Q ≃ₐ[κ] A₀(red(f)) := e.extendScalarsOfSurjective (S := κ) residue_surjective
  have hPrime : q'.asIdeal.primeCompl.map eκ.toRingEquiv.toMonoidHom = q.asIdeal.primeCompl :=
    e.toRingEquiv.map_primeCompl_comap_eq q.asIdeal
  let E := IsLocalization.algEquivOfAlgEquiv (Localization.AtPrime q'.asIdeal)
    (Localization.AtPrime q.asIdeal) eκ hPrime
  exact E.toLinearEquiv.finrank_eq

end Polynomial

section Valuation

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) {d : ℕ}
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O
local notation "σ" => Fin d
local notation "P" => MvPolynomial σ O
local notation "P₀" => MvPolynomial σ κ

/-- An isolated common zero of the reductions of d equations in d variables has
finitely many integral lifts. The sum of their generic local lengths equals the
dimension of the residual local algebra at that zero. -/
theorem residue_lift_at_isolated_zero
    (f : σ → P) (t : σ → κ)
    (ht : ∀ i, aeval t (polynomialResidue O (f i)) = 0)
    (hIsolated : IsOpen {polynomialSystemPointPrime (fun i => polynomialResidue O (f i)) t ht}) :
    let p := RingHom.ker (polynomialSystemResiduePoint O f t ht).toRingHom
    let _ : p.IsPrime := RingHom.ker_isPrime _
    ∃ hFinite : Module.Finite O (Localization.AtPrime p),
      let _ : Module.Finite O (Localization.AtPrime p) := hFinite
      Finite (PolynomialResidueTuples O f t) ∧
        finiteSchemeLength K (K ⊗[O] Localization.AtPrime p) =
          Module.finrank κ (Localization.AtPrime
            (polynomialSystemPointPrime (fun i => polynomialResidue O (f i)) t ht).asIdeal) := by
  classical
  let _ : IsAlgClosed κ := valuation_residue_isAlgClosed v
  let fs := List.ofFn f
  let I := Ideal.ofList fs
  let B := P ⧸ I
  let J := specialFiberIdeal O B
  let g := polynomialSystemResiduePoint O f t ht
  let p := RingHom.ker g.toRingHom
  let _ : p.IsPrime := RingHom.ker_isPrime _
  let f₀ (i : σ) := polynomialResidue O (f i)
  let I₀ := Ideal.ofList (List.ofFn f₀)
  let p₀ := polynomialSystemPointPrime f₀ t ht
  let q₀ := p₀.asIdeal.comap (Ideal.Quotient.mk I₀)
  let e := polynomialSystemSpecialEquivOfFn O f
  let q := p₀.comap e.toRingHom
  have hp : J ≤ p := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro o ho
    change g (algebraMap O B o) = 0
    rw [g.commutes]
    exact (residue_eq_zero_iff o).mpr ho
  have hOpen : IsOpen {q} := by
    rw [← Set.image_singleton]
    exact (PrimeSpectrum.isHomeomorph_comap_of_bijective e.bijective).isOpenMap _ hIsolated
  let _ : Algebra.FinitePresentation O B := Algebra.FinitePresentation.quotient
    ⟨fs.toFinset, by simp [I, Ideal.ofList]⟩
  let _ : Algebra.QuasiFiniteAt O p := quasiFiniteAt_of_isolated_special O B q hOpen
  have hAmbient :
      p.comap (Ideal.Quotient.mk I) = q₀.comap (polynomialResidue O (ι := σ)).toRingHom := by
    ext a
    change g (Ideal.Quotient.mk I a) = 0 ↔
      polynomialSystemPoint f₀ t ht (Ideal.Quotient.mk I₀ (polynomialResidue O a)) = 0
    rw [polynomialSystemResiduePoint_mk, polynomialSystemPoint_mk]
  have hList : fs.map (polynomialResidue O) = List.ofFn f₀ := List.map_ofFn
  have hReg₀ : IsWeaklyRegular (Localization.AtPrime q₀)
      ((fs.map (polynomialResidue O)).map (algebraMap P₀ (Localization.AtPrime q₀))) := by
    rw [hList]
    exact isolated_polynomial_system_regular f₀ t ht hIsolated
  have hReg : RegularResidueEquations v fs p := by
    let key (x : PrimeSpectrum P) :=
      let A := Localization.AtPrime x.asIdeal
      let N := specialFiberIdeal O A
      IsWeaklyRegular (A ⧸ N) ((fs.map (algebraMap P A)).map (Ideal.Quotient.mk N))
    have hEq : (⟨p.comap (Ideal.Quotient.mk I), inferInstance⟩ : PrimeSpectrum P) =
        ⟨q₀.comap (polynomialResidue O).toRingHom, inferInstance⟩ := PrimeSpectrum.ext hAmbient
    exact (congrArg key hEq).mpr (localized_polynomial_residue_regular O q₀ fs hReg₀)
  let hFinite := valuation_localization_finite v p (Ideal.map_le_iff_le_comap.mp hp)
  let _ : Module.Finite O (Localization.AtPrime p) := hFinite
  obtain ⟨hPts, hLen⟩ := residue_lift_at_regular_zero v fs p hp hReg
  let _ : Finite (ResiduePoints O p) := hPts
  exact ⟨hFinite, Finite.of_equiv _ (polynomialResidueTuplesEquiv O f t ht),
    hLen.trans (polynomialSystemSpecialLength_eq O f p₀ hp)⟩

end Valuation

end Counting