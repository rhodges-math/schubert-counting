module

public import SchubertCounting.Paper.CountingPerturbConjChart
public import SchubertCounting.Paper.CountingPerturbCenter

/-! # The coefficient field of the chart formulas

The values of the `t_j` are independent modulo the span of the chart values, and all
coefficients computed by the chart formulas and formal inversion are rational in those
coordinates.

At a point `q` of `𝔽` with nonzero coordinates of independent values `W`, evaluation
`ℂ[q] → 𝔽` is injective, so it extends to the field of fractions; its image `centerField q` is
the field `ℂ(q)`.
* `valVec_mem_span`: a nonzero element of `ℂ(q)` has its value in the `ℚ`-span of `W`;
* `anchor_eq_of_sub_mem_span`: two anchors whose values differ by an element of the span of the
  parameter values `W` (2.37) coincide (the anchor values are independent modulo `span W`).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries SeriesFields IterPuiseux

variable {n b d : ℕ}

section Field

variable {q : Fin d → IterPuiseux b} (hq : ∀ i, q i ≠ 0)
  (hW : LinearIndependent ℚ fun i => valVec b (q i))
include hq hW

/-- Evaluation at `q` is injective on polynomials, since the coordinates of `q` have independent
values. -/
theorem aeval_injective :
    Function.Injective (MvPolynomial.aeval q : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  by_contra h
  exact aeval_ne_zero hq hW h hf

/-- The extension `ℂ(q) → 𝔽` of evaluation at `q` to the field of fractions. -/
noncomputable def evalFrac : FractionRing (MvPolynomial (Fin d) ℂ) →+* IterPuiseux b :=
  IsFractionRing.lift (aeval_injective hq hW)

/-- **The field `ℂ(q)`** inside `𝔽`. -/
noncomputable def centerField : Subfield (IterPuiseux b) := (evalFrac hq hW).fieldRange

/-- The evaluation of rational functions sends the variable `X_i` to `q_i`. -/
theorem evalFrac_X (i : Fin d) :
    evalFrac hq hW (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))
      (MvPolynomial.X i)) = q i := by
  rw [evalFrac, IsFractionRing.lift_algebraMap]
  simp

/-- **A nonzero element of `ℂ(q)` has its value in the span of the values of `q`.** -/
theorem valVec_mem_span {x : IterPuiseux b} (hx : x ∈ centerField hq hW) (hx0 : x ≠ 0) :
    valVec b x ∈ Submodule.span ℚ (Set.range fun i => valVec b (q i)) := by
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨N, D, hD, rfl⟩ := IsFractionRing.div_surjective
    (A := MvPolynomial (Fin d) ℂ) y
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  rw [map_div₀, evalFrac, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at hx0 ⊢
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hx0
  obtain ⟨hN1, hN2⟩ := aeval_valVec hq hW hN0
  obtain ⟨hD1, hD2⟩ := aeval_valVec hq hW hD0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hN1 hD1 hN2 hD2 ⊢
  rw [div_eq_mul_inv, valVec_mul b hN1 (inv_ne_zero hD1), valVec_inv b hD1, hN2, hD2]
  exact Submodule.add_mem _ (polyVec_mem_span _ N) (Submodule.neg_mem _ (polyVec_mem_span _ D))

end Field

section Anchor

variable {z : Equiv.Perm (Fin n)} {L : Label n d} {ω : LowerPos n → Fin b → ℚ}

/-- **The anchor values are independent modulo the span of the parameter values**: two anchors
whose values differ by an element of `span W` coincide. -/
theorem anchor_eq_of_sub_mem_span (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω)
    {e₁ e₂ : LowerPos n} (h1 : L.anchor e₁ = e₁) (h2 : L.anchor e₂ = e₂)
    (h : ω e₁ - ω e₂ ∈ Submodule.span ℚ (Set.range (L.values ω))) : e₁ = e₂ := by
  classical
  have hc := hL.card_nonAnchor
  have hle : Submodule.span ℚ (Set.range (L.values ω)) ≤
      Submodule.span ℚ (Set.range (L.anchorDiff ω hc)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp only [Label.values, hc, ↓reduceDIte]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hle h)
  set na := L.nonAnchorAt hc
  set c : LowerPos n → ℚ := fun p => ((if e₁ = p then 1 else 0) - if e₂ = p then 1 else 0) -
    ∑ k, g k * ((if na k = p then 1 else 0) - if L.anchor (na k) = p then 1 else 0)
  have hsum : ∑ p, c p • ω p = 0 := by
    have e : ∑ p, c p • ω p = (ω e₁ - ω e₂) - ∑ k, g k • L.anchorDiff ω hc k := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_smul, mul_sub, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_comm (f := fun p k => if na k = p then _ else _),
        Finset.sum_comm (f := fun p k => if L.anchor (na k) = p then _ else _)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Label.anchorDiff, smul_sub,
        Finset.sum_sub_distrib, na]
    rw [e, hg, sub_self]
  have h0 := Fintype.linearIndependent_iff.1 hω c hsum
  have hg0 : g = 0 := by
    funext k
    have hk := h0 (na k)
    have hn : L.anchor (na k) ≠ na k := L.anchor_nonAnchorAt_ne hc k
    have he1 : ¬ e₁ = na k := fun h => hn (h ▸ h1)
    have he2 : ¬ e₂ = na k := fun h => hn (h ▸ h2)
    simp only [c, he1, he2, ↓reduceIte, sub_self, zero_sub, neg_eq_zero] at hk
    rw [Finset.sum_eq_single k] at hk
    · have : ¬ L.anchor (na k) = na k := hn
      simpa [this] using hk
    · intro l _ hl
      have h1' : ¬ na l = na k := fun h => hl (L.nonAnchorAt_injective hc h)
      have h2' : ¬ L.anchor (na l) = na k := fun h => hn (by rw [← h, hL.anchor_anchor])
      simp [h1', h2']
    · simp
  rw [hg0] at hg
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hg
  exact hω.injective (sub_eq_zero.1 hg.symm)

end Anchor

section Center

variable {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}
  {q : Fin (numParams a a' z) → IterPuiseux b} (hq : ∀ i, q i ≠ 0)
  (hW : LinearIndependent ℚ fun i => valVec b (q i))

variable {ω : LowerPos n → Fin b → ℚ} {t : AllowedPos z → IterPuiseux b}

end Center

end Counting
