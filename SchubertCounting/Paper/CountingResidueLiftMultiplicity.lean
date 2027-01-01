module

public import SchubertCounting.Paper.CountingResidueAlgebraic
public import SchubertCounting.Paper.CountingResidueGenericLocalRings
public import SchubertCounting.Paper.CountingResidueIsolatedLift

/-! # Reduction modulo the maximal ideal of `ν_ω` (Lemma 3.5)

* `intermediate_residue_eq_constants`: part (i), every residue class of an intermediate field
  contains exactly one constant, so `Res(F) = 𝕜`.
* `integralLiftMultiplicity`: the multiplicity over `K` of an integral common zero, the
  dimension of the local ring of `K[X]/(f)` at it.
* `residue_lift_multiplicities_sum`: part (ii), the integral zeros reducing to an isolated
  residual zero of multiplicity `m` are finite in number, with multiplicities summing to `m`.
* `residue_constants_and_lift_multiplicity`: **Lemma 3.5**, both parts.
-/

@[expose] public section

namespace Counting

open IsLocalRing MvPolynomial TensorProduct

section Lift

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) {d : ℕ}
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O
local notation "σ" => Fin d
local notation "P" => MvPolynomial σ O

/-- An integral common zero of a polynomial system over `O` is a common zero over `K`. -/
theorem integral_zero_baseChange_zero (f : σ → P) (x : σ → O)
    (hx : ∀ i, aeval x (f i) = 0) (i : σ) :
    aeval (fun j => (x j : K)) (polynomialSystemBaseChange K f i) = 0 := by
  have h := aeval_algebraMap_apply K x (f i)
  rw [hx i, map_zero] at h
  rw [polynomialSystemBaseChange, aeval_map_algebraMap]
  exact h

/-- The multiplicity over `K` of an integral zero of `f` reducing to `t`: the dimension over `K`
of the local ring of `K[X]/(f)` at that zero. -/
noncomputable def integralLiftMultiplicity (f : σ → P) (t : σ → κ)
    (x : PolynomialResidueTuples O f t) : ℕ :=
  Module.finrank K (Localization.AtPrime (polynomialSystemPointPrime
    (polynomialSystemBaseChange K f) (fun i => (x.val i : K))
    (integral_zero_baseChange_zero v f x.val x.property.1)).asIdeal)

private theorem finrank_pointPrime_congr (g : σ → MvPolynomial σ K) {y y' : σ → K}
    (hy : ∀ i, aeval y (g i) = 0) (hy' : ∀ i, aeval y' (g i) = 0) (h : y = y') :
    Module.finrank K (Localization.AtPrime (polynomialSystemPointPrime g y hy).asIdeal) =
      Module.finrank K (Localization.AtPrime (polynomialSystemPointPrime g y' hy').asIdeal) := by
  subst h
  rfl

variable [IsAlgClosed K]

/-- **Lemma 3.5(ii).** Let `f₁, …, f_d ∈ O[X₁, …, X_d]` and let `t` be an isolated common zero
of their reductions, of multiplicity `m`. Then finitely many common zeros of the `f_i` in `O^d`
reduce to `t`, and the sum of their multiplicities over `K` is `m`. -/
theorem residue_lift_multiplicities_sum (f : σ → P) (t : σ → κ)
    (ht : ∀ i, aeval t (polynomialResidue O (f i)) = 0)
    (hIsolated : IsOpen {polynomialSystemPointPrime (fun i => polynomialResidue O (f i)) t ht}) :
    Finite (PolynomialResidueTuples O f t) ∧
      ∑ᶠ x : PolynomialResidueTuples O f t, integralLiftMultiplicity v f t x =
        Module.finrank κ (Localization.AtPrime
          (polynomialSystemPointPrime (fun i => polynomialResidue O (f i)) t ht).asIdeal) := by
  classical
  have hLift := residue_lift_at_isolated_zero v f t ht hIsolated
  obtain ⟨hFinite, hFin, hLen⟩ := hLift
  refine ⟨hFin, ?_⟩
  let p := RingHom.ker (polynomialSystemResiduePoint O f t ht).toRingHom
  let _ : p.IsPrime := RingHom.ker_isPrime _
  let _ : Module.Finite O (Localization.AtPrime p) := hFinite
  let G := K ⊗[O] Localization.AtPrime p
  let _ : Fintype (PolynomialResidueTuples O f t) := Fintype.ofFinite _
  let R := polynomialResidueTuplesEquiv O f t ht
  let E : PolynomialResidueTuples O f t ≃ (G →ₐ[K] K) :=
    R.symm.trans (genericLocalPointsEquiv v p).symm
  have hCoords (x : PolynomialResidueTuples O f t) :
      genericPointCoords f p (E x) = fun i => (x.val i : K) := by
    funext i
    have h1 : genericLocalPointsEquiv v p (E x) = R.symm x := Equiv.apply_symm_apply _ _
    have h2 : R (R.symm x) = x := Equiv.apply_symm_apply _ _
    calc genericPointCoords f p (E x) i =
          ((genericLocalPointsEquiv v p (E x)).val
            (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) (X i)) : K) := rfl
      _ = ((R.symm x).val (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) (X i)) : K) := by
          rw [h1]
      _ = ((R (R.symm x)).val i : K) := rfl
      _ = (x.val i : K) := by rw [h2]
  have hTerm (x : PolynomialResidueTuples O f t) : integralLiftMultiplicity v f t x =
      Module.finrank K (Localization.AtPrime
        (finiteAlgebraPointEquivPrime K G (E x)).asIdeal) :=
    (finrank_pointPrime_congr _ _ _ (hCoords x).symm).trans
      (finrank_genericLocalRing_eq f p (E x)).symm
  rw [finsum_eq_sum_of_fintype, ← hLen]
  dsimp only [finiteSchemeLength]
  let _ : IsArtinianRing G := IsArtinianRing.of_finite K G
  let _ : Fintype (PrimeSpectrum G) := Fintype.ofFinite _
  exact Fintype.sum_equiv (E.trans (finiteAlgebraPointEquivPrime K G)) _ _ hTerm

end Lift

section Constants

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
variable {Γ σ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ] [Fintype σ]

/-- **Lemma 3.5(i).** For every intermediate field `𝕜 ⊆ F ⊆ K`, with the restriction of `ν`,
every residue class of `F` contains exactly one constant of `𝕜`; that is, `Res(F) = 𝕜`. -/
theorem intermediate_residue_eq_constants (ν : AddValuation K (WithTop Γ))
    (r : σ → K) [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) K]
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (F : IntermediateField k K)
    (y : ResidueField (ν.toValuation.comap (algebraMap F K)).valuationSubring) :
    ∃! c : k, ∃ z : (ν.toValuation.comap (algebraMap F K)).valuationSubring,
      (z : F) = algebraMap k F c ∧ residue _ z = y := by
  let O := (ν.toValuation.comap (algebraMap F K)).valuationSubring
  let e := independentlyValuedIntermediateResidue ν r hr hConst hW F
  have he (c : k) (z : O) (hz : (z : F) = algebraMap k F c) : e c = residue O z := by
    change residue O _ = residue O z
    congr 1
    exact Subtype.ext hz.symm
  have hMem (c : k) : algebraMap k F c ∈ O := by
    change ν.toValuation (algebraMap F K (algebraMap k F c)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    by_cases hc : c = 0
    · simp [hc]
    · exact (show ν.toValuation (algebraMap k K c) = 1 from hConst c hc).le
  refine ⟨e.symm y, ⟨⟨algebraMap k F (e.symm y), hMem _⟩, rfl, ?_⟩, ?_⟩
  · rw [← he _ _ rfl, RingEquiv.apply_symm_apply]
  · rintro c ⟨z, hz, hy⟩
    apply e.injective
    rw [he c z hz, hy, RingEquiv.apply_symm_apply]

end Constants

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
variable {Γ σ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ] [Fintype σ]

/-- **Lemma 3.5.** Let `ν` be a valuation on the algebraically closed field `K`, trivial on
`𝕜`, such that `K` is algebraic over `𝕜(r)` for a family `r` of nonzero elements with rationally
independent values (in the paper, `K` is an algebraic closure of `𝕜(g)` and `r = g`). Write
`O` for the valuation ring of `ν`.

1. For every intermediate field `𝕜 ⊆ F ⊆ K`, every residue class of `F` contains exactly one
  constant, so `Res(F) = 𝕜`.
2. Let `f₁, …, f_d ∈ O[X₁, …, X_d]`, and let `t` be an isolated common zero of their reductions
  of multiplicity `m`. Then there are finitely many common zeros of the `f_i` in `O^d` reducing
  to `t`, and the sum of their multiplicities over `K` is `m`. -/
theorem residue_constants_and_lift_multiplicity (ν : AddValuation K (WithTop Γ))
    (r : σ → K) [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) K]
    (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i))) :
    (∀ (F : IntermediateField k K)
      (y : ResidueField (ν.toValuation.comap (algebraMap F K)).valuationSubring),
      ∃! c : k, ∃ z : (ν.toValuation.comap (algebraMap F K)).valuationSubring,
        (z : F) = algebraMap k F c ∧ residue _ z = y) ∧
    ∀ {d : ℕ} (f : Fin d → MvPolynomial (Fin d) ν.toValuation.valuationSubring)
      (t : Fin d → ResidueField ν.toValuation.valuationSubring)
      (ht : ∀ i, aeval t (polynomialResidue _ (f i)) = 0),
      IsOpen {polynomialSystemPointPrime (fun i => polynomialResidue _ (f i)) t ht} →
      Finite (PolynomialResidueTuples _ f t) ∧
        ∑ᶠ x : PolynomialResidueTuples _ f t, integralLiftMultiplicity ν.toValuation f t x =
          Module.finrank (ResidueField ν.toValuation.valuationSubring) (Localization.AtPrime
            (polynomialSystemPointPrime (fun i => polynomialResidue _ (f i)) t ht).asIdeal) :=
  ⟨intermediate_residue_eq_constants ν r hr hConst hW,
    fun f t ht hIsolated => residue_lift_multiplicities_sum ν.toValuation f t ht hIsolated⟩

end Counting
