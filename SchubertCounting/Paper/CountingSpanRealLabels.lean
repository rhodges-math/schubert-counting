module

public import SchubertCounting.Paper.CountingSpanGenericValuation
public import SchubertCounting.Paper.CountingGaussTransferPriority
public import SchubertCounting.Paper.CountingAdmissible

/-! # A real priority preserves the finitely many label tests -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial Finset

variable {n b : ℕ} (a a' z : Equiv.Perm (Fin n))

open Classical in
/-- The denominator and Cramer numerators tested for one label. -/
noncomputable def labelTestPolynomials (L : Label n (numParams a a' z)) :
    Finset (MvPolynomial (Fin (numParams a a' z)) ℂ) :=
  insert (anchorDet a a' z L)
    ((univ.product univ).image fun p => cramerNum a a' z L p.1 p.2)

/-- The finite vector whose sign tests a nonzero graph entry. -/
noncomputable def labelHatVector (ω : LowerPos n → Fin b → ℚ)
    (L : Label n (numParams a a' z)) (e : LowerPos n) (f : AllowedPos z) : Fin b → ℚ :=
  polyVec (L.values ω) (cramerNum a a' z L e f) - polyVec (L.values ω) (anchorDet a a' z L) +
    ω (anchorRows z L f) - monoVal ω L e

open Classical in
/-- The vectors needed for the Monge inequalities, least polynomial terms and graph inequalities
over every candidate label. -/
noncomputable def realLabelComparisonVectors (ω : LowerPos n → Fin b → ℚ) :
    Finset (Fin b → ℚ) :=
  insert 0
    (((univ.product univ).image fun p => ω p.1 + ω p.2) ∪
      ((labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z))).biUnion fun L =>
        ((labelTestPolynomials a a' z L).biUnion fun p =>
          insert (polyVec (L.values ω) p) (p.support.image (expVal (L.values ω)))) ∪
          ((univ.product univ).image fun p => labelHatVector a a' z ω L p.1 p.2)))

variable {a a' z}

/-- A real comparison preserves both the least exponent and the strict gaps above it. -/
private theorem realPriority_weightedTerm (δ : ℝ) (W : Fin (numParams a a' z) → Fin b → ℚ)
    {f : MvPolynomial (Fin (numParams a a' z)) ℂ} {m : Fin (numParams a a' z) →₀ ℕ}
    (hm : m ∈ f.support) :
    weightedTerm (genericCoefficientValue ℝ)
        (genericMonomialWeight (fun i => realPriority δ b (W i))) f m =
      ↑(realPriority δ b (expVal W m)) := by
  rw [weightedTerm, genericCoefficientValue_ne_zero (mem_support_iff.mp hm), zero_add,
    WithTop.coe_inj]
  change m.sum (fun i k => k • realPriority δ b (W i)) = _
  rw [Finsupp.sum_fintype m (fun i (k : ℕ) => k • realPriority δ b (W i))
    (fun i => zero_nsmul (realPriority δ b (W i))), expVal, map_sum]
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]

/-- The real-valued minimum of the weighted support, with zero as the finite value of zero. -/
noncomputable def realLabelPolyValue (δ : ℝ) (W : Fin (numParams a a' z) → Fin b → ℚ)
    (p : MvPolynomial (Fin (numParams a a' z)) ℂ) : ℝ :=
  (weightedGauss (genericCoefficientValue ℝ)
    (genericMonomialWeight (fun i => realPriority δ b (W i))) p).untopD 0

/-- If the finite support comparisons are preserved, the real minimum is the translated
lexicographic minimum. -/
theorem realLabelPolyValue_eq (δ : ℝ) (W : Fin (numParams a a' z) → Fin b → ℚ)
    (p : MvPolynomial (Fin (numParams a a' z)) ℂ)
    (h : ∀ m ∈ p.support, toLex (polyVec W p) < toLex (expVal W m) →
      realPriority δ b (polyVec W p) < realPriority δ b (expVal W m)) :
    realLabelPolyValue δ W p = realPriority δ b (polyVec W p) := by
  by_cases hp : p = 0
  · subst p
    simp [realLabelPolyValue, polyVec]
  let v := genericCoefficientValue ℝ
  let q := genericMonomialWeight (fun i => realPriority δ b (W i))
  have he : weightedGauss v q p = (realPriority δ b (polyVec W p) : WithTop ℝ) := by
    apply le_antisymm
    · have hh := weightedGauss_le_term v q p (lowExp W p)
      rw [realPriority_weightedTerm δ W (lowExp_mem W hp), expVal_lowExp W hp] at hh
      exact hh
    · apply Finset.le_inf_iff.mpr
      intro m hm
      rw [realPriority_weightedTerm δ W hm, WithTop.coe_le_coe]
      rcases lt_or_eq_of_le (polyVec_le W hm) with hlt | he
      · exact (h m hm hlt).le
      · rw [toLex_inj.mp he]
  exact congrArg (WithTop.untopD 0) he

variable (a a' z)

/-- The graph entry's value computed with the real Gauss minimum. -/
noncomputable def realLabelHatValue (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Label n (numParams a a' z)) (e : LowerPos n) (f : AllowedPos z) : WithTop ℝ :=
  if cramerNum a a' z L e f = 0 then ⊤ else
    ↑(realLabelPolyValue δ (L.values ω) (cramerNum a a' z L e f) -
      realLabelPolyValue δ (L.values ω) (anchorDet a a' z L) +
      realPriority δ b (ω (anchorRows z L f)) - realPriority δ b (monoVal ω L e))

/-- The real-valued consistency test for the same anchor graph. -/
def RealLabelConsistent (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Label n (numParams a a' z)) : Prop :=
  anchorDet a a' z L ≠ 0 ∧ ∀ e f,
    (anchorRows z L f = L.anchor e → realLabelHatValue a a' z δ ω L e f = 0) ∧
    (anchorRows z L f ≠ L.anchor e → 0 < realLabelHatValue a a' z δ ω L e f)

variable {a a' z}

/-- A positive transcendental real priority preserves the Monge and label comparisons
and any additional finite family of comparisons. -/
theorem exists_realLabelPriority_preserving (ω : LowerPos n → Fin b → ℚ) (hm : IsStrictMonge ω)
    (extra : Finset ((Fin b → ℚ) × (Fin b → ℚ))) :
    ∃ δ : ℝ, 0 < δ ∧ Transcendental ℚ δ ∧
      IsStrictMongeValue (fun e => realPriority δ b (ω e)) ∧
      (∀ L ∈ labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z)),
        RealLabelConsistent a a' z δ ω L ↔ IsConsistent a a' z ω L) ∧
      (∀ L ∈ labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z)),
        ∀ p ∈ labelTestPolynomials a a' z L, ∀ m ∈ p.support,
          toLex (polyVec (L.values ω) p) < toLex (expVal (L.values ω) m) →
            realPriority δ b (polyVec (L.values ω) p) <
              realPriority δ b (expVal (L.values ω) m)) ∧
      ∀ x ∈ extra, toLex x.1 < toLex x.2 → realPriority δ b x.1 < realPriority δ b x.2 := by
  classical
  let S := realLabelComparisonVectors a a' z ω
  let Cand := labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z))
  obtain ⟨δ, hδ, ht, hCompare⟩ := exists_realPriority_preserving ((S.product S) ∪ extra)
  let φ := realPriority δ b
  have hCompare' {x y : Fin b → ℚ} (hx : x ∈ S) (hy : y ∈ S) (h : toLex x < toLex y) :
      φ x < φ y := hCompare (x, y) (mem_union_left _ (mem_product.mpr ⟨hx, hy⟩)) h
  have hZero : (0 : Fin b → ℚ) ∈ S := mem_insert_self _ _
  have hSum (i j : LowerPos n) : ω i + ω j ∈ S :=
    mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩))
  have hLabel (L : Label n (numParams a a' z)) (hL : L ∈ Cand) :
      ∀ x ∈ (((labelTestPolynomials a a' z L).biUnion fun p =>
        insert (polyVec (L.values ω) p) (p.support.image (expVal (L.values ω)))) ∪
        ((univ.product univ).image fun p => labelHatVector a a' z ω L p.1 p.2)), x ∈ S :=
    fun x hx => mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨L, hL, hx⟩))
  have hPoly (L : Label n (numParams a a' z)) (hL : L ∈ Cand)
      (p : MvPolynomial (Fin (numParams a a' z)) ℂ) (hp : p ∈ labelTestPolynomials a a' z L)
      (m : Fin (numParams a a' z) →₀ ℕ) (hm : m ∈ p.support)
      (hh : toLex (polyVec (L.values ω) p) < toLex (expVal (L.values ω) m)) :
      φ (polyVec (L.values ω) p) < φ (expVal (L.values ω) m) := by
    apply hCompare' _ _ hh
    · exact hLabel L hL _ (mem_union_left _ (mem_biUnion.mpr ⟨p, hp, mem_insert_self _ _⟩))
    · exact hLabel L hL _ (mem_union_left _ (mem_biUnion.mpr
        ⟨p, hp, mem_insert_of_mem (mem_image.mpr ⟨m, hm, rfl⟩)⟩))
  refine ⟨δ, hδ, ht, ?_, ?_, hPoly, fun x hx => hCompare x (mem_union_right _ hx)⟩
  · intro i k j l hjl hli hik
    rw [← map_add φ, ← map_add φ]
    exact hCompare' (hSum _ _) (hSum _ _) (hm i j k l hjl hli hik)
  · intro L hL
    have hD : realLabelPolyValue δ (L.values ω) (anchorDet a a' z L) =
        φ (polyVec (L.values ω) (anchorDet a a' z L)) :=
      realLabelPolyValue_eq δ _ _ (hPoly L hL _ (mem_insert_self _ _))
    have hN (e : LowerPos n) (f : AllowedPos z) :
        realLabelPolyValue δ (L.values ω) (cramerNum a a' z L e f) =
          φ (polyVec (L.values ω) (cramerNum a a' z L e f)) :=
      realLabelPolyValue_eq δ _ _ (hPoly L hL _
        (mem_insert_of_mem (mem_image.mpr ⟨(e, f), mem_univ _, rfl⟩)))
    have hTests (e : LowerPos n) (f : AllowedPos z) :
        (realLabelHatValue a a' z δ ω L e f = 0 ↔ hatVal a a' z ω L e f = 0) ∧
        (0 < realLabelHatValue a a' z δ ω L e f ↔ 0 < hatVal a a' z ω L e f) := by
      by_cases hz : cramerNum a a' z L e f = 0
      · simp [realLabelHatValue, hatVal, hz]
      let x := labelHatVector a a' z ω L e f
      have hx : x ∈ S := hLabel L hL _ (mem_union_right _ (mem_image.mpr ⟨(e, f), mem_univ _, rfl⟩))
      have hReal : realLabelHatValue a a' z δ ω L e f = ↑(φ x) := by
        simp only [realLabelHatValue, hz, ite_false, hN, hD, x, labelHatVector, map_sub, map_add, φ]
      have hLex : hatVal a a' z ω L e f = ↑(toLex x) := by
        simp only [hatVal, hz, ite_false, x, labelHatVector]
      rw [hReal, hLex]
      constructor
      · change (↑(φ x) : WithTop ℝ) = ↑(0 : ℝ) ↔
          (↑(toLex x) : WithTop (Lex (Fin b → ℚ))) = ↑(toLex (0 : Fin b → ℚ))
        simp only [WithTop.coe_inj, toLex_inj]
        exact map_eq_zero_iff φ (realPriority_injective ht b)
      · change (↑(0 : ℝ) : WithTop ℝ) < ↑(φ x) ↔
          (↑(toLex (0 : Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) < ↑(toLex x)
        rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]
        refine ⟨fun hp => ?_, fun hh => by
          simpa only [map_zero] using hCompare' hZero hx hh⟩
        rcases lt_trichotomy (toLex x) (toLex (0 : Fin b → ℚ)) with hh | hh | hh
        · exact False.elim (not_lt_of_gt hp (by simpa only [map_zero] using hCompare' hx hZero hh))
        · exact False.elim ((ne_of_gt hp) (by rw [toLex_inj.mp hh, map_zero]))
        · exact hh
    constructor
    · rintro ⟨hD, hrow⟩
      exact ⟨hD, fun e f => ⟨fun h => (hTests e f).1.mp ((hrow e f).1 h),
        fun h => (hTests e f).2.mp ((hrow e f).2 h)⟩⟩
    · rintro ⟨hD, hrow⟩
      exact ⟨hD, fun e f => ⟨fun h => (hTests e f).1.mpr ((hrow e f).1 h),
        fun h => (hTests e f).2.mpr ((hrow e f).2 h)⟩⟩

/-- One positive transcendental real priority preserves every Monge and label comparison. -/
theorem exists_realLabelPriority (ω : LowerPos n → Fin b → ℚ) (hm : IsStrictMonge ω) :
    ∃ δ : ℝ, 0 < δ ∧ Transcendental ℚ δ ∧
      IsStrictMongeValue (fun e => realPriority δ b (ω e)) ∧
      (∀ L ∈ labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z)),
        RealLabelConsistent a a' z δ ω L ↔ IsConsistent a a' z ω L) ∧
      ∀ L ∈ labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z)),
        ∀ p ∈ labelTestPolynomials a a' z L, ∀ m ∈ p.support,
          toLex (polyVec (L.values ω) p) < toLex (expVal (L.values ω) m) →
            realPriority δ b (polyVec (L.values ω) p) <
              realPriority δ b (expVal (L.values ω) m) := by
  obtain ⟨δ, hδ, ht, hMonge, hLabel, hPoly, _⟩ := exists_realLabelPriority_preserving ω hm ∅
  exact ⟨δ, hδ, ht, hMonge, hLabel, hPoly⟩

end Counting
