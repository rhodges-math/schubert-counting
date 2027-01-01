module

public import SchubertCounting.Paper.CountingResidueCoordinateRegular
public import SchubertCounting.Paper.CountingResidueParameterRegular

/-! # A square polynomial system is a complete intersection at an isolated zero -/

@[expose] public section

namespace Counting

open IsLocalRing MvPolynomial RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {d : ℕ}
local notation "σ" => Fin d

/-- Evaluation at a common zero of a polynomial system factors through its
coordinate algebra. -/
noncomputable def polynomialSystemPoint (f : σ → MvPolynomial σ R) (t : σ → S)
    (ht : ∀ i, aeval t (f i) = 0) :
    (MvPolynomial σ R ⧸ Ideal.ofList (List.ofFn f)) →ₐ[R] S := by
  let I := Ideal.ofList (List.ofFn f)
  have h : I ≤ RingHom.ker (aeval (R := R) t).toRingHom := Ideal.span_le.mpr fun p hp => by
    change p ∈ List.ofFn f at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ht i
  exact Ideal.Quotient.liftₐ I (aeval t) fun _ hp => h hp

/-- Evaluation on the quotient agrees with polynomial evaluation on representatives. -/
theorem polynomialSystemPoint_mk (f : σ → MvPolynomial σ R) (t : σ → S)
    (ht : ∀ i, aeval t (f i) = 0) (p : MvPolynomial σ R) :
    polynomialSystemPoint f t ht (Ideal.Quotient.mk _ p) = aeval t p := rfl

/-- Polynomial system points are the tuples at which all equations vanish. -/
noncomputable def polynomialSystemPointsEquiv (f : σ → MvPolynomial σ R) :
    ((MvPolynomial σ R ⧸ Ideal.ofList (List.ofFn f)) →ₐ[R] S) ≃
      {t : σ → S // ∀ i, aeval t (f i) = 0} := by
  let I := Ideal.ofList (List.ofFn f)
  let φ := Ideal.Quotient.mkₐ R I
  have hEval (x : (MvPolynomial σ R ⧸ I) →ₐ[R] S) :
      aeval (fun i => x (φ (X i))) = x.comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.comp_apply]
  refine ⟨fun x => ⟨fun i => x (φ (X i)), fun i => ?_⟩,
    fun q => polynomialSystemPoint f q.val q.property, ?_, ?_⟩
  · rw [hEval, AlgHom.comp_apply]
    change x (Ideal.Quotient.mk I (f i)) = 0
    have hi : f i ∈ I := by
      apply Ideal.subset_span
      change f i ∈ List.ofFn f
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]
  · intro x
    apply AlgHom.ext
    intro p
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective p
    change polynomialSystemPoint f (fun i => x (φ (X i))) _ (Ideal.Quotient.mk I u) = x (φ u)
    rw [polynomialSystemPoint_mk, hEval, AlgHom.comp_apply]
  · intro q
    apply Subtype.ext
    funext i
    change polynomialSystemPoint f q.val q.property (Ideal.Quotient.mk I (X i)) = q.val i
    rw [polynomialSystemPoint_mk, aeval_X]

variable {F : Type*} [Field F] [Infinite F]

/-- The prime representing a common zero over a coefficient field. -/
noncomputable def polynomialSystemPointPrime (f : σ → MvPolynomial σ F) (t : σ → F)
    (ht : ∀ i, aeval t (f i) = 0) :
    PrimeSpectrum (MvPolynomial σ F ⧸ Ideal.ofList (List.ofFn f)) :=
  ⟨RingHom.ker (polynomialSystemPoint f t ht).toRingHom, RingHom.ker_isPrime _⟩

private theorem krullDimLE_zero_of_isArtinian (C : Type*) [CommRing C] [IsArtinianRing C] :
    Ring.KrullDimLE 0 C :=
  .mk₀ fun I hI => by
    let _ : I.IsPrime := hI
    exact IsArtinianRing.isMaximal_of_isPrime I

/-- Over an infinite field, d equations in d variables form a regular sequence after
localizing the ambient polynomial ring at an isolated common zero. -/
theorem isolated_polynomial_system_regular (f : σ → MvPolynomial σ F) (t : σ → F)
    (ht : ∀ i, aeval t (f i) = 0)
    (hIsolated : IsOpen {polynomialSystemPointPrime f t ht}) :
    let I := Ideal.ofList (List.ofFn f)
    let p := polynomialSystemPointPrime f t ht
    let q := p.asIdeal.comap (Ideal.Quotient.mk I)
    let A := Localization.AtPrime q
    IsWeaklyRegular A ((List.ofFn f).map (algebraMap (MvPolynomial σ F) A)) := by
  classical
  let P := MvPolynomial σ F
  let I := Ideal.ofList (List.ofFn f)
  let B := P ⧸ I
  let p := polynomialSystemPointPrime f t ht
  let q := p.asIdeal.comap (Ideal.Quotient.mk I)
  let A := Localization.AtPrime q
  let J := I.map (algebraMap P A)
  let C := Localization.AtPrime p.asIdeal
  let e := quotientAtPrimeEquiv I p.asIdeal
  let π : A →+* C := e.toRingHom.comp (Ideal.Quotient.mk J)
  have hπsurj : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  let _ : IsLocalHom π := IsLocalHom.of_surjective (R := A) (S := C) π hπsurj
  let _ : Algebra.QuasiFiniteAt F p.asIdeal := Algebra.QuasiFiniteAt.of_isOpen_singleton p hIsolated
  let _ : Module.Finite F C := Algebra.WeaklyQuasiFiniteAt.finite_localization p.asIdeal
  let _ : IsArtinianRing C := IsArtinianRing.of_finite F C
  let _ : Ring.KrullDimLE 0 C := krullDimLE_zero_of_isArtinian C
  let x (i : σ) : A := algebraMap P A (X i - MvPolynomial.C (t i))
  have hx (i : σ) : x i ∈ maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply Ideal.mem_map_of_mem
    change polynomialSystemPoint f t ht (Ideal.Quotient.mk I (X i - MvPolynomial.C (t i))) = 0
    rw [polynomialSystemPoint_mk]
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hPow (i : σ) : ∃ m : ℕ, x i ^ m ∈ J := by
    have hπ : π (x i) ∈ maximalIdeal C := (map_maximalIdeal_le π) (Ideal.mem_map_of_mem π (hx i))
    rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal] at hπ
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hπ
    refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp (e.injective ?_)⟩
    change π (x i ^ m) = e 0
    rw [map_pow, map_zero]
    exact hm
  choose m hm using hPow
  let ws := List.ofFn fun i => x i ^ m i
  let fs := (List.ofFn f).map (algebraMap P A)
  have hWeak : IsWeaklyRegular A ws := by
    have h := (coordinate_diff_powers_weaklyRegular t m).of_flat (S := A)
    have hf : (algebraMap P A) ∘ (fun i : σ => (X i - MvPolynomial.C (t i)) ^ m i) =
        fun i => x i ^ m i := by
      funext i
      exact map_pow (algebraMap P A) _ _
    rw [List.map_ofFn, hf] at h
    exact h
  have hEq : Ideal.ofList fs = J := (Ideal.map_ofList _ _).symm
  have hFsmax (a : A) (ha : a ∈ fs) : a ∈ maximalIdeal A := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply Ideal.mem_map_of_mem
    change polynomialSystemPoint f t ht (Ideal.Quotient.mk I (f i)) = 0
    rw [polynomialSystemPoint_mk]
    exact ht i
  have hw (a : A) (ha : a ∈ ws) : a ∈ Ideal.ofList fs := by
    rw [hEq]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hm i
  have hWmax (a : A) (ha : a ∈ ws) : a ∈ maximalIdeal A :=
    (show Ideal.ofList fs ≤ maximalIdeal A from Ideal.span_le.mpr hFsmax) (hw a ha)
  have hlen : ws.length = fs.length := by simp [ws, fs]
  exact (generators_regular_of_regular_sequence F fs ws hFsmax hlen hw
    (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A hWmax hWeak)).toIsWeaklyRegular

end Counting
