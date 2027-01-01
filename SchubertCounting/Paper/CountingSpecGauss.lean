module

public import SchubertCounting.Paper.CountingSpecReal
public import SchubertCounting.Paper.CountingSpecDefs

/-! # Real specialization of a lexicographic Gauss valuation

Corollary 5.8. `ν = lexGauss c` is the Gauss valuation on `K(z)` trivial on `K` with
`ν(z_i) = c_i ∈ ℚ^N`, and `ν^δ = trivialGauss (φ_δ ∘ c)` the real one with
`ν^δ(z_i) = φ_δ(ν(z_i))`.

* `trivialGauss_algebraMap`, `lexGauss_algebraMap`: on a nonzero polynomial both are the least
  value of a monomial of its support.
* `gauss_specialization`: **Corollary 5.8**.
* `gauss_specialization_family`: its final assertion, a common `ε` for finitely many Gauss
  valuations and sets, over possibly different ground fields.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Finset GaussSeries

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ] {b : ℕ}

omit [Fintype σ] in
/-- The monomial weights commute with additive maps of the values. -/
theorem gaussCosts_comp_hom {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] (f : Γ →+ Γ')
    (c : σ → Γ) : gaussCosts (f ∘ c) = f.comp (gaussCosts c) := by
  classical
  apply Finsupp.addHom_ext
  intro i m
  simp only [gaussCosts_single, Function.comp_apply, AddMonoidHom.comp_apply, map_nsmul]

omit [Fintype σ] in
private theorem weightedGauss_trivial {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (w : (σ →₀ ℕ) →+ Γ) (P : MvPolynomial σ K) :
    weightedGauss (trivialValuation Γ) w P = P.support.inf fun m => ↑(w m) := by
  refine Finset.inf_congr rfl fun m hm => ?_
  rw [weightedTerm, trivialValuation_of_ne Γ (mem_support_iff.mp hm), zero_add]

/-- On a polynomial, the real Gauss valuation trivial on `K` is the least monomial value. -/
theorem trivialGauss_algebraMap (γ : σ → ℝ) (P : MvPolynomial σ K) :
    trivialGauss γ (algebraMap _ (FractionRing (MvPolynomial σ K)) P) =
      P.support.inf fun m => ↑(gaussCosts γ m) := by
  rw [trivialGauss, weightedGaussFrac_algebraMap]
  refine Finset.inf_congr rfl fun m hm => ?_
  rw [weightedTerm, zeroConstantValuation_of_ne (mem_support_iff.mp hm), zero_add]

/-- On a polynomial, the lexicographic Gauss valuation is the least monomial value. -/
theorem lexGauss_algebraMap (c : σ → Fin b → ℚ) (P : MvPolynomial σ K) :
    lexGauss c (algebraMap _ (FractionRing (MvPolynomial σ K)) P) =
      P.support.inf fun m => ↑(toLex (gaussCosts c m)) := by
  rw [lexGauss, weightedGaussFrac_algebraMap, weightedGauss_trivial]
  refine Finset.inf_congr rfl fun m _ => ?_
  let t : (Fin b → ℚ) →+ Lex (Fin b → ℚ) :=
    { toFun := toLex, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h := congrArg (fun f : (σ →₀ ℕ) →+ Lex (Fin b → ℚ) => f m) (gaussCosts_comp_hom t c)
  exact congrArg _ h

/-- The real value of a nonzero polynomial is the image of its lexicographic value, when
`φ_δ` preserves the comparisons of its monomial values. -/
private theorem real_poly_value (δ : ℝ) (c : σ → Fin b → ℚ) {P : MvPolynomial σ K}
    (hP : P ≠ 0)
    (hcmp : ∀ m ∈ P.support, ∀ m' ∈ P.support, toLex (gaussCosts c m) < toLex (gaussCosts c m') →
      realPriority δ b (gaussCosts c m) < realPriority δ b (gaussCosts c m')) :
    ∃ x : Lex (Fin b → ℚ), lexGauss c (algebraMap _ (FractionRing (MvPolynomial σ K)) P) = ↑x ∧
      trivialGauss (realPriority δ b ∘ c) (algebraMap _ (FractionRing (MvPolynomial σ K)) P) =
        ↑(realPriority δ b (ofLex x)) := by
  have hs := support_nonempty.mpr hP
  obtain ⟨m, hm, hmin⟩ := Finset.exists_mem_eq_inf' hs fun m => toLex (gaussCosts c m)
  have hle (m' : σ →₀ ℕ) (hm' : m' ∈ P.support) :
      toLex (gaussCosts c m) ≤ toLex (gaussCosts c m') := by
    rw [← hmin]
    exact Finset.inf'_le _ hm'
  have hφ (m' : σ →₀ ℕ) : gaussCosts (realPriority δ b ∘ c) m' =
      realPriority δ b (gaussCosts c m') :=
    congrArg (fun f : (σ →₀ ℕ) →+ ℝ => f m')
      (gaussCosts_comp_hom (realPriority δ b).toAddMonoidHom c)
  refine ⟨toLex (gaussCosts c m), ?_, ?_⟩
  · rw [lexGauss_algebraMap, ← hmin, Finset.coe_inf']
    rfl
  · rw [trivialGauss_algebraMap]
    apply le_antisymm
    · refine (Finset.inf_le hm).trans_eq ?_
      rw [hφ]
      rfl
    · refine Finset.le_inf fun m' hm' => ?_
      rw [hφ, WithTop.coe_le_coe]
      change realPriority δ b (gaussCosts c m) ≤ realPriority δ b (gaussCosts c m')
      rcases lt_or_eq_of_le (hle m' hm') with h | h
      · exact (hcmp m hm m' hm' h).le
      · rw [toLex_inj.mp h]

/-- The values of all monomials of a polynomial. -/
private def supportValues (c : σ → Fin b → ℚ) (P : MvPolynomial σ K) : Finset (Fin b → ℚ) :=
  P.support.image (gaussCosts c)

/-- **Corollary 5.8.** Let `ν = lexGauss c` be the Gauss valuation on `K(z)` trivial on `K`
with `ν(z_i) = c_i ∈ ℚ^N`, and `ν^δ` the real Gauss valuation trivial on `K` with
`ν^δ(z_i) = φ_δ(ν(z_i))`. For finite `𝓕 ⊆ ℚ^N` and finite `𝓡 ⊆ K(z)^×` there is `ε > 0` such that
for every transcendental `δ ∈ (0, ε)`, `φ_δ` preserves the lexicographic order on `𝓕` and
`ν^δ(f) = φ_δ(ν(f))` for every `f ∈ 𝓡`. -/
theorem gauss_specialization (c : σ → Fin b → ℚ) (F : Finset (Fin b → ℚ))
    (R : Finset (FractionRing (MvPolynomial σ K))) (hR : ∀ f ∈ R, f ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      (∀ v ∈ F, ∀ w ∈ F, toLex v < toLex w → realPriority δ b v < realPriority δ b w) ∧
      ∀ f ∈ R, trivialGauss (realPriority δ b ∘ c) f =
        ↑(realPriority δ b (ofLex (val0 (lexGauss c) f))) := by
  classical
  let RF := FractionRing (MvPolynomial σ K)
  have hrep (f : RF) : ∃ A B : MvPolynomial σ K, B ≠ 0 ∧
      f = algebraMap _ RF A / algebraMap _ RF B := by
    obtain ⟨A, B, hB, he⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) f
    exact ⟨A, B, nonZeroDivisors.ne_zero hB, he.symm⟩
  choose A B hB hAB using hrep
  let F' := F ∪ R.biUnion fun f => supportValues c (A f) ∪ supportValues c (B f)
  obtain ⟨ε, hε, hord⟩ := (real_specialization (b := b)).2 F'
  refine ⟨ε, hε, fun δ h0 hδ ht => ⟨fun v hv w hw => hord δ h0 hδ v
    (mem_union_left _ hv) w (mem_union_left _ hw), fun f hf => ?_⟩⟩
  have hA : A f ≠ 0 := by
    intro h0'
    apply hR f hf
    rw [hAB f, h0', map_zero, zero_div]
  have hsub (P : MvPolynomial σ K) (hP : P = A f ∨ P = B f) (m : σ →₀ ℕ) (hm : m ∈ P.support) :
      gaussCosts c m ∈ F' := by
    refine mem_union_right _ (mem_biUnion.mpr ⟨f, hf, ?_⟩)
    rcases hP with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ hm)
    · exact mem_union_right _ (mem_image_of_mem _ hm)
  have hcmp (P : MvPolynomial σ K) (hP : P = A f ∨ P = B f) :
      ∀ m ∈ P.support, ∀ m' ∈ P.support, toLex (gaussCosts c m) < toLex (gaussCosts c m') →
        realPriority δ b (gaussCosts c m) < realPriority δ b (gaussCosts c m') :=
    fun m hm m' hm' => hord δ h0 hδ _ (hsub P hP m hm) _ (hsub P hP m' hm')
  obtain ⟨x, hx, hx'⟩ := real_poly_value δ c hA (hcmp _ (Or.inl rfl))
  obtain ⟨y, hy, hy'⟩ := real_poly_value δ c (hB f) (hcmp _ (Or.inr rfl))
  have hlex : lexGauss c f = ↑(x - y) := by
    rw [hAB f, AddValuation.map_div, hx, hy]
    rfl
  rw [show val0 (lexGauss c) f = x - y by rw [val0, hlex]; rfl, hAB f, AddValuation.map_div, hx',
    hy']
  change _ = ((realPriority δ b (ofLex x - ofLex y) : ℝ) : WithTop ℝ)
  rw [map_sub]
  rfl

/-- **Corollary 5.8, final assertion.** For finitely many Gauss valuations and sets, over
possibly different ground fields, one `ε > 0` serves all of them. -/
theorem gauss_specialization_family {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, Field (K i)] {σ : ι → Type*} [∀ i, Fintype (σ i)]
    (c : ∀ i, σ i → Fin b → ℚ) (F : ι → Finset (Fin b → ℚ))
    (R : ∀ i, Finset (FractionRing (MvPolynomial (σ i) (K i))))
    (hR : ∀ i, ∀ f ∈ R i, f ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ → ∀ i,
      (∀ v ∈ F i, ∀ w ∈ F i, toLex v < toLex w → realPriority δ b v < realPriority δ b w) ∧
      ∀ f ∈ R i, trivialGauss (realPriority δ b ∘ c i) f =
        ↑(realPriority δ b (ofLex (val0 (lexGauss (c i)) f))) := by
  obtain ⟨ε, hε, h⟩ := exists_eps_forall (P := fun i δ => Transcendental ℚ δ →
      (∀ v ∈ F i, ∀ w ∈ F i, toLex v < toLex w → realPriority δ b v < realPriority δ b w) ∧
      ∀ f ∈ R i, trivialGauss (realPriority δ b ∘ c i) f =
        ↑(realPriority δ b (ofLex (val0 (lexGauss (c i)) f))))
    fun i => gauss_specialization (c i) (F i) (R i) (hR i)
  exact ⟨ε, hε, fun δ h0 hδ ht i => h δ h0 hδ i ht⟩

end

end Counting.Spec
