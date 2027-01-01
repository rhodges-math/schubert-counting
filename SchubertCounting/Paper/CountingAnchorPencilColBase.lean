module

public import SchubertCounting.Paper.CountingAnchorPencilColLinear
public import SchubertCounting.Paper.CountingSpecDefs
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Gauss valuations under renaming and splitting of the indeterminates

Two descriptions of the field `K(q, 𝐗, 𝐘)` occur in Section 6.4: the rational function field in
all the indeterminates, and the field of central fractions in `q` over `K(𝐗, 𝐘)`. The Gauss
valuation trivial on `K`, with values `W` on `q` and `0` on the entries of `𝐗, 𝐘`, is the same
on both: the coefficient of a monomial in `q` is a nonzero polynomial in `𝐗, 𝐘` exactly when
one of its monomials survives.

* `weightedGaussFrac_renameFrac`: renaming the indeterminates injectively transports the Gauss
  valuation with the transported values.
* `coeff_sumAlgEquiv`: the coefficients of `K[σ ⊕ τ] ≅ K[τ][σ]`.
* `splitFrac`: the map `K(σ ⊕ τ) → K(τ)(ι)` sending `σ` to central indeterminates along an
  injection `σ → ι`.
* `fractionGaussValue_splitFrac`: the Gauss valuation of `K(τ)(ι)` restricts to the one of
  `K(σ ⊕ τ)` with value `0` on `τ`.
-/

@[expose] public section

namespace Counting.AnchorColumn

open MvPolynomial Finset CentralMultivar GaussSeries

noncomputable section

section Rename

variable {K σ τ : Type*} [Field K] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) (c : τ → Γ) {f : σ → τ}

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- Renaming the exponent vector: `c(f_* m) = (c ∘ f)(m)`. -/
theorem gaussCosts_mapDomain (m : σ →₀ ℕ) :
    gaussCosts c (m.mapDomain f) = gaussCosts (c ∘ f) m := by
  classical
  have h : (gaussCosts c).comp (Finsupp.mapDomain.addMonoidHom f) = gaussCosts (c ∘ f) := by
    apply Finsupp.addHom_ext
    intro i k
    simp [Finsupp.mapDomain_single, gaussCosts_single]
  exact congrArg (fun F : (σ →₀ ℕ) →+ Γ => F m) h

/-- Renaming the indeterminates injectively preserves the Gauss value of a polynomial, with the
transported values. -/
theorem weightedGauss_rename (hf : Function.Injective f) (P : MvPolynomial σ K) :
    weightedGauss v (gaussCosts c) (rename f P) = weightedGauss v (gaussCosts (c ∘ f)) P := by
  classical
  rw [weightedGauss, support_rename_of_injective hf, Finset.inf_image]
  refine Finset.inf_congr rfl fun m _ => ?_
  rw [Function.comp_apply, weightedTerm, weightedTerm, coeff_rename_mapDomain _ hf,
    gaussCosts_mapDomain]

variable [Fintype σ] [Fintype τ]

/-- **Renaming the indeterminates injectively** transports the Gauss valuation of the rational
function field. -/
theorem weightedGaussFrac_renameFrac (hf : Function.Injective f)
    (x : FractionRing (MvPolynomial σ K)) :
    weightedGaussFrac v (gaussCosts c) (renameFrac hf x) =
      weightedGaussFrac v (gaussCosts (c ∘ f)) x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) x
  rw [map_div₀, renameFrac_algebraMap, renameFrac_algebraMap, AddValuation.map_div,
    AddValuation.map_div, weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap,
    weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap, weightedGauss_rename v c hf,
    weightedGauss_rename v c hf]

end Rename

section Split

variable (K σ τ : Type*) [Field K]

/-- **The coefficients of `K[σ ⊕ τ] ≅ K[τ][σ]`.** -/
theorem coeff_sumAlgEquiv (P : MvPolynomial (σ ⊕ τ) K) (m₁ : σ →₀ ℕ) (m₂ : τ →₀ ℕ) :
    ((sumAlgEquiv K σ τ P).coeff m₁).coeff m₂ =
      P.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [← single_eq_monomial]
    simp only [sumAlgEquiv, AlgEquiv.trans_apply, AddMonoidAlgebra.domCongr_single]
    obtain ⟨⟨n₁, n₂⟩, hn⟩ : ∃ p, Finsupp.sumFinsuppAddEquivProdFinsupp m = p := ⟨_, rfl⟩
    have hm : m = Finsupp.sumFinsuppAddEquivProdFinsupp.symm (n₁, n₂) := by
      rw [← hn, AddEquiv.symm_apply_apply]
    rw [hn, AddMonoidAlgebra.curryAlgEquiv_single, hm]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      (Finsupp.sumFinsuppAddEquivProdFinsupp (M := ℕ) (α := σ) (β := τ)).symm.injective.eq_iff,
      Prod.mk.injEq]
    by_cases h1 : m₁ = n₁ <;> by_cases h2 : m₂ = n₂ <;> simp [h1, h2]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]

variable {K σ τ}

local notation "Kτ" => FractionRing (MvPolynomial τ K)

/-- The polynomial map `K[σ ⊕ τ] → K(τ)[σ]`. -/
def splitPoly : MvPolynomial (σ ⊕ τ) K →+* MvPolynomial σ Kτ :=
  (map (algebraMap (MvPolynomial τ K) Kτ)).comp (sumAlgEquiv K σ τ).toRingEquiv.toRingHom

/-- The splitting sends `X_(inl i)` to `X_i`. -/
theorem splitPoly_X_inl (i : σ) : splitPoly (X (Sum.inl i) : MvPolynomial (σ ⊕ τ) K) = X i := by
  simp [splitPoly]

/-- The splitting sends `X_(inr j)` to the constant `X_j` of `K(τ)`. -/
theorem splitPoly_X_inr (j : τ) :
    splitPoly (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) K) =
      C (algebraMap (MvPolynomial τ K) Kτ (X j)) := by
  simp [splitPoly]

/-- The splitting `K[σ ⊕ τ] → K(τ)[σ]` is injective. -/
theorem splitPoly_injective : Function.Injective (splitPoly (K := K) (σ := σ) (τ := τ)) :=
  (map_injective (σ := σ) _ (IsFractionRing.injective (MvPolynomial τ K) Kτ)).comp
    (sumAlgEquiv K σ τ).injective

/-- The monomials in `σ` of `splitPoly P` are the `σ`-parts of the monomials of `P`. -/
theorem support_splitPoly [DecidableEq σ] (P : MvPolynomial (σ ⊕ τ) K) :
    (splitPoly P).support =
      P.support.image fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).1 := by
  ext m₁
  rw [splitPoly, RingHom.comp_apply, support_map_of_injective _ (IsFractionRing.injective _ _),
    Finset.mem_image, mem_support_iff]
  constructor
  · intro h
    obtain ⟨m₂, hm₂⟩ := MvPolynomial.ne_zero_iff.1 h
    refine ⟨Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m₁, m₂), ?_, by simp⟩
    rw [mem_support_iff, ← coeff_sumAlgEquiv]
    exact hm₂
  · rintro ⟨m, hm, rfl⟩ h
    have h2 := congrArg (fun p : MvPolynomial τ K => p.coeff
      (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      coeff_sumAlgEquiv, Prod.mk.eta, AddEquiv.symm_apply_apply] at h2
    exact mem_support_iff.1 hm h2

variable {ι : Type*} [Fintype ι] {qIdx : σ → ι}

/-- Splitting `K[σ ⊕ τ]`, renaming the central indeterminates along `qIdx` and passing to fractions
is injective. -/
theorem splitCentral_injective (hq : Function.Injective qIdx) :
    Function.Injective ((ofPoly : Polys Kτ ι →+* Frac Kτ ι).comp
      ((rename qIdx).toRingHom.comp (splitPoly (K := K) (σ := σ) (τ := τ)))) :=
  ofPoly_injective.comp ((rename_injective _ hq).comp splitPoly_injective)

/-- **The map `K(σ ⊕ τ) → K(τ)(ι)`**: `σ` goes to central indeterminates along `qIdx`, and
`τ` to constants. -/
def splitFrac (hq : Function.Injective qIdx) :
    FractionRing (MvPolynomial (σ ⊕ τ) K) →+* Frac Kτ ι :=
  IsFractionRing.lift (A := MvPolynomial (σ ⊕ τ) K) (K := FractionRing (MvPolynomial (σ ⊕ τ) K))
    (L := Frac Kτ ι) (splitCentral_injective hq)

/-- On polynomials, `splitFrac` is the splitting followed by the renaming by `qIdx`. -/
theorem splitFrac_algebraMap (hq : Function.Injective qIdx) (P : MvPolynomial (σ ⊕ τ) K) :
    splitFrac hq (algebraMap _ _ P) = ofPoly (rename qIdx (splitPoly P)) :=
  IsFractionRing.lift_algebraMap (A := MvPolynomial (σ ⊕ τ) K)
    (K := FractionRing (MvPolynomial (σ ⊕ τ) K)) (L := Frac Kτ ι) (splitCentral_injective hq) P

variable [LinearOrder ι] [WellFoundedLT ι] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (W : ι → Γ)

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- The cost `(W ∘ qIdx, 0)` of an exponent vector on `σ ⊕ τ` is the cost `W` of its
`σ`-part renamed by `qIdx`. -/
theorem gaussCosts_elim_zero (m : σ ⊕ τ →₀ ℕ) :
    gaussCosts (Sum.elim (W ∘ qIdx) 0) m =
      gaussCosts W ((Finsupp.sumFinsuppAddEquivProdFinsupp m).1.mapDomain qIdx) := by
  classical
  rw [gaussCosts_mapDomain]
  have h : (gaussCosts (Sum.elim (W ∘ qIdx) 0) : (σ ⊕ τ →₀ ℕ) →+ Γ) =
      (gaussCosts (W ∘ qIdx)).comp ((AddMonoidHom.fst _ _).comp
        Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom) := by
    apply Finsupp.addHom_ext
    rintro (i | j) k <;> simp [gaussCosts_single]
  exact congrArg (fun F : (σ ⊕ τ →₀ ℕ) →+ Γ => F m) h

variable [Fintype σ] [Fintype τ]

/-- **The Gauss valuation of `K(τ)(ι)` restricts to the one of `K(σ ⊕ τ)`** that is trivial on
`K`, has values `W ∘ qIdx` on `σ` and `0` on `τ`. -/
theorem fractionGaussValue_splitFrac (hq : Function.Injective qIdx)
    (x : FractionRing (MvPolynomial (σ ⊕ τ) K)) :
    fractionGaussValue (gaussCosts W) (splitFrac hq x) =
      weightedGaussFrac (Spec.trivialValuation Γ) (gaussCosts (Sum.elim (W ∘ qIdx) 0)) x := by
  classical
  have hpoly (P : MvPolynomial (σ ⊕ τ) K) :
      fractionGaussValue (gaussCosts W) (ofPoly (rename qIdx (splitPoly P) : Polys Kτ ι)) =
        weightedGauss (Spec.trivialValuation Γ) (gaussCosts (Sum.elim (W ∘ qIdx) 0)) P := by
    rw [fractionGaussValue_ofPoly_eq]
    change (rename qIdx (splitPoly P)).support.inf _ = _
    rw [support_rename_of_injective hq, support_splitPoly, Finset.image_image, Finset.inf_image,
      weightedGauss]
    refine Finset.inf_congr rfl fun m hm => ?_
    rw [weightedTerm, Spec.trivialValuation_of_ne _ (mem_support_iff.1 hm), zero_add,
      gaussCosts_elim_zero]
    rfl
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (σ ⊕ τ) K) x
  rw [map_div₀, splitFrac_algebraMap, splitFrac_algebraMap, AddValuation.map_div,
    AddValuation.map_div, hpoly, hpoly, weightedGaussFrac_algebraMap,
    weightedGaussFrac_algebraMap]

end Split

end

end Counting.AnchorColumn
