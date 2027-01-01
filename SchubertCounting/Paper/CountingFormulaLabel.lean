module

public import SchubertCounting.Paper.CountingFormulaAnchors
public import SchubertCounting.Paper.CountingFormulaResidue

/-!
# Each solution determines a consistent label (proof of Theorem 1.5)

At a solution with independent parameter values `W`, the partition of the lower positions into
the `m` cosets modulo the span of `W`, with first positions `J`, gives an invertible `M_J`; in
row `e` of `G(q) g_J` the lowest term comes from the anchor `j(e)`, and its exponent `α_e`
satisfies (2.37). This gives the label `solutionLabel` of the solution:
* `isLabel_solutionLabel`: it is a label (Definition 2.34);
* `values_solutionLabel`: its values (2.37) are `W`;
* `isConsistent_solutionLabel`: it is consistent (Definition 2.38).
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial Matrix

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

namespace ValuedSolution

variable (S : ValuedSolution a a' z ω)

/-- The partition into cosets, anchored at the canonical anchors (with zero rows). -/
noncomputable def cosetLabel : Label n (numParams a a' z) := ⟨S.canon, 0⟩

/-- The partition into cosets has `m` anchors. -/
theorem card_anchor_cosetLabel (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    Fintype.card S.cosetLabel.Anchor = Fintype.card (AllowedPos z) := by
  rw [← S.card_canon hω hdim]
  exact Fintype.card_of_subtype S.canonSet fun e => S.mem_canonSet

variable {S} (hc : Fintype.card S.cosetLabel.Anchor = Fintype.card (AllowedPos z))
include hc

/-- The anchors are in pairwise distinct cosets. -/
theorem anchorRows_distinct :
    ∀ f g, S.SameCoset (anchorRows z S.cosetLabel f) (anchorRows z S.cosetLabel g) → f = g :=
  fun f g h => anchorRows_injective hc (S.eq_of_canon (anchor_anchorRows hc f)
    (anchor_anchorRows hc g) h)

/-- The column of the anchor of `e`. -/
noncomputable def anchorCol (e : LowerPos n) : AllowedPos z :=
  Classical.choose (exists_anchorRows hc (L := S.cosetLabel) (S.canon_canon e))

/-- The column of the anchor of `e` is matched with the canonical anchor of `e`. -/
theorem anchorRows_anchorCol (e : LowerPos n) :
    anchorRows z S.cosetLabel (anchorCol hc e) = S.canon e :=
  Classical.choose_spec (exists_anchorRows hc (L := S.cosetLabel) (S.canon_canon e))

/-- `det M_J ≠ 0`. -/
theorem anchorDet_ne_zero : anchorDet a a' z S.cosetLabel ≠ 0 :=
  S.det_rows_ne_zero _ (anchorRows_distinct hc)

/-- **The lowest term comes from the anchor**: in row `e` of Cramer's rule the
summand of lowest value is at the column of the anchor of `e`, and its value is that of
`g_e det M_J(q)`. -/
theorem lowest_anchorCol (e : LowerPos n) :
    cramerNum a a' z S.cosetLabel e (anchorCol hc e) ≠ 0 ∧
      polyVec S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) + ω (S.canon e) =
        polyVec S.W (anchorDet a a' z S.cosetLabel) + ω e ∧
      ∀ f, f ≠ anchorCol hc e → cramerNum a a' z S.cosetLabel e f ≠ 0 →
        toLex (polyVec S.W (anchorDet a a' z S.cosetLabel) + ω e) <
          toLex (polyVec S.W (cramerNum a a' z S.cosetLabel e f) +
            ω (anchorRows z S.cosetLabel f)) := by
  obtain ⟨f₀, h0, hv, hlt⟩ := S.exists_lowest_column _ (anchorRows_distinct hc) e
  have hv' : polyVec S.W (cramerNum a a' z S.cosetLabel e f₀) +
      ω (anchorRows z S.cosetLabel f₀) = polyVec S.W (anchorDet a a' z S.cosetLabel) + ω e := hv
  have hco : S.SameCoset e (anchorRows z S.cosetLabel f₀) := by
    have : ω e - ω (anchorRows z S.cosetLabel f₀) =
        polyVec S.W (cramerNum a a' z S.cosetLabel e f₀) -
          polyVec S.W (anchorDet a a' z S.cosetLabel) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, ← hv', add_comm]
    rw [SameCoset, this]
    exact Submodule.sub_mem _ (polyVec_mem_span _ _) (polyVec_mem_span _ _)
  have hf₀ : f₀ = anchorCol hc e := by
    refine anchorRows_injective hc ?_
    rw [anchorRows_anchorCol hc, S.canon_eq hco]
    exact (anchor_anchorRows hc f₀).symm
  subst hf₀
  refine ⟨h0, ?_, hlt⟩
  rw [← anchorRows_anchorCol hc e]
  exact hv'

/-- **The row `α_e`**: the exponent of the lowest term of `G_{e j(e)} = D_{e j(e)} / det M_J`. -/
noncomputable def labelRow (e : LowerPos n) : Fin (numParams a a' z) → ℤ :=
  fun i => (lowExp S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) i : ℤ) -
    (lowExp S.W (anchorDet a a' z S.cosetLabel) i : ℤ)

/-- **(2.37)** for the rows: `α_e W = ω_e - ω_{j(e)}`. -/
theorem rowVal_labelRow (e : LowerPos n) :
    rowVal S.W (labelRow hc e) = ω e - ω (S.canon e) := by
  obtain ⟨h0, hv, -⟩ := lowest_anchorCol hc e
  have h1 : labelRow hc e = (fun i => (lowExp S.W (cramerNum a a' z S.cosetLabel e
      (anchorCol hc e)) i : ℤ)) - fun i => (lowExp S.W (anchorDet a a' z S.cosetLabel) i : ℤ) :=
    rfl
  rw [h1, rowVal_sub, ← expVal_eq_rowVal, ← expVal_eq_rowVal, expVal_lowExp _ h0,
    expVal_lowExp _ (anchorDet_ne_zero hc)]
  rw [sub_eq_sub_iff_add_eq_add, hv, add_comm]

/-- **The label of the solution**: the cosets, with anchors their first positions, and the rows
`α_e` of the lowest terms. -/
noncomputable def solutionLabel : Label n (numParams a a' z) := ⟨S.canon, labelRow hc⟩

/-- The label of the solution has the anchors of the cosets. -/
theorem anchorRows_solutionLabel :
    anchorRows z (solutionLabel hc) = anchorRows z S.cosetLabel := rfl

/-- The Cramer numerators of the label of the solution. -/
theorem cramerNum_solutionLabel :
    cramerNum a a' z (solutionLabel hc) = cramerNum a a' z S.cosetLabel := rfl

/-- The anchor determinant of the label of the solution. -/
theorem anchorDet_solutionLabel :
    anchorDet a a' z (solutionLabel hc) = anchorDet a a' z S.cosetLabel := rfl

/-- The label of the solution has `ℓ(w)` nonanchors, when `m + ℓ(w) = N`. -/
theorem card_nonAnchor_solutionLabel
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    Fintype.card (solutionLabel hc).NonAnchor = numParams a a' z := by
  have h := Fintype.card_subtype_compl (fun e : LowerPos n => S.canon e = e)
  have h2 : Fintype.card (solutionLabel hc).NonAnchor =
      Fintype.card {e : LowerPos n // ¬ S.canon e = e} := Fintype.card_congr (Equiv.refl _)
  have h3 : Fintype.card {e : LowerPos n // S.canon e = e} = Fintype.card (AllowedPos z) :=
    (Fintype.card_congr (Equiv.refl _)).trans hc
  have h4 : numLower n = Fintype.card (LowerPos n) := rfl
  omega

/-- The rows vanish at the anchors. -/
theorem labelRow_anchor {e : LowerPos n} (he : S.canon e = e) : labelRow hc e = 0 := by
  have hcol := anchorRows_anchorCol hc e
  rw [he] at hcol
  have hN : cramerNum a a' z S.cosetLabel e (anchorCol hc e) = anchorDet a a' z S.cosetLabel := by
    have := cramerNum_anchorRows a a' z S.cosetLabel (anchorCol hc e) (anchorCol hc e)
    rw [hcol] at this
    simpa using this
  funext i
  simp [labelRow, hN]

/-- **The bound `α_e ∈ [-m, m]^ℓ(w)`**: `D_{e j(e)}` and `det M_J` are determinants of order `m`
with
multiaffine entries, so each parameter has exponent between `0` and `m` in either. -/
theorem labelRow_bound (e : LowerPos n) (i : Fin (numParams a a' z)) :
    |labelRow hc e i| ≤ Fintype.card (AllowedPos z) := by
  obtain ⟨h0, -, -⟩ := lowest_anchorCol hc e
  have h1 : lowExp S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) i ≤
      Fintype.card (AllowedPos z) := by
    refine (monomial_le_degreeOf i (lowExp_mem S.W h0)).trans ?_
    rw [cramerNum_eq_det]
    exact degreeOf_det_rows_le a a' z _ i
  have h2 : lowExp S.W (anchorDet a a' z S.cosetLabel) i ≤ Fintype.card (AllowedPos z) :=
    (monomial_le_degreeOf i (lowExp_mem S.W (anchorDet_ne_zero hc))).trans
      (degreeOf_det_rows_le a a' z _ i)
  simp only [labelRow]
  rw [abs_le]
  constructor <;> omega

omit hc in
/-- `∑_k v_k (α_k W) = (v 𝓔) W`. -/
theorem sum_smul_rowVal {d b : ℕ} (W : Fin d → Fin b → ℚ) (P : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) : ∑ k, (v k : ℚ) • rowVal W (P k) = rowVal W (v ᵥ* P) := by
  simp only [rowVal, vecMul, dotProduct, Finset.smul_sum, smul_smul, Int.cast_sum, Int.cast_mul,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- **`𝓔` is nonsingular**: the right sides `ω_e - ω_{j(e)}` of (2.37) are independent. -/
theorem det_exponentMatrix_solutionLabel (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    (solutionLabel hc).exponentMatrix.det ≠ 0 := by
  have hcard := card_nonAnchor_solutionLabel hc hdim
  intro h0
  obtain ⟨v, hv, hvP⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hind := (solutionLabel hc).linearIndependent_anchorDiff_of hcard S.canon_canon hω
  have hrow : ∀ k, (solutionLabel hc).anchorDiff ω hcard k =
      rowVal S.W ((solutionLabel hc).exponentMatrix k) := by
    intro k
    simp only [Label.anchorDiff, Label.exponentMatrix, hcard, ↓reduceDIte]
    exact (rowVal_labelRow hc _).symm
  have hsum : ∑ k, (v k : ℚ) • (solutionLabel hc).anchorDiff ω hcard k = 0 := by
    rw [Finset.sum_congr rfl fun k _ => by rw [hrow k], sum_smul_rowVal, hvP]
    simp [rowVal]
  have h1 := Fintype.linearIndependent_iff.1 hind _ hsum
  exact hv (funext fun k => by exact_mod_cast h1 k)

/-- **The label of a solution is a label** (Definition 2.34). -/
theorem isLabel_solutionLabel (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    (solutionLabel hc).IsLabel z where
  anchor_le e := S.canon_le (S.sameCoset_refl e)
  anchor_anchor := S.canon_canon
  card_anchor := hc
  card_nonAnchor := card_nonAnchor_solutionLabel hc hdim
  row_anchor _ he := labelRow_anchor hc he
  row_bound := labelRow_bound hc
  det_ne := det_exponentMatrix_solutionLabel hc hω hdim

/-- **Its values (2.37) are the values `W` of the parameters.** -/
theorem values_solutionLabel (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    (solutionLabel hc).values ω = S.W :=
  (Label.values_unique (isLabel_solutionLabel hc hω hdim) ω
    fun e _ => rowVal_labelRow hc e).symm

/-- **The label of a solution is consistent** (Definition 2.38): in row `e` of `Ĝ` the entry at
`j(e)` has value zero and every other entry has strictly positive value. -/
theorem isConsistent_solutionLabel (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    IsConsistent a a' z ω (solutionLabel hc) := by
  have hL := isLabel_solutionLabel hc hω hdim
  refine ⟨by rw [anchorDet_solutionLabel]; exact anchorDet_ne_zero hc,
    fun e f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · rw [anchorRows_solutionLabel] at hf
    have hfe : f = anchorCol hc e :=
      anchorRows_injective hc (hf.trans (anchorRows_anchorCol hc e).symm)
    subst hfe
    obtain ⟨h0, hv, -⟩ := lowest_anchorCol hc e
    simp only [hatVal, cramerNum_solutionLabel, anchorDet_solutionLabel,
      anchorRows_solutionLabel, h0, ↓reduceIte, monoVal_eq hL, anchorRows_anchorCol hc e,
      values_solutionLabel hc hω hdim]
    have : polyVec S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) -
        polyVec S.W (anchorDet a a' z S.cosetLabel) + ω (S.canon e) - ω e = 0 := by
      rw [show ∀ A B C D : Fin b → ℚ, A - B + C - D = (A + C) - (B + D) by
        intros; abel, hv, sub_self]
    rw [this]
    rfl
  · rw [anchorRows_solutionLabel] at hf
    have hfe : f ≠ anchorCol hc e := fun h => hf (by
      rw [h, anchorRows_anchorCol hc e]; rfl)
    by_cases hN : cramerNum a a' z S.cosetLabel e f = 0
    · simp only [hatVal, cramerNum_solutionLabel, hN, ↓reduceIte]
      exact WithTop.coe_lt_top 0
    · have hlt := (lowest_anchorCol hc e).2.2 f hfe hN
      simp only [hatVal, cramerNum_solutionLabel, anchorDet_solutionLabel,
        anchorRows_solutionLabel, hN, ↓reduceIte, monoVal_eq hL, values_solutionLabel hc hω hdim]
      rw [show ∀ A B C D : Fin b → ℚ, A - B + C - D = (A + C) - (B + D) by
        intros; abel]
      exact WithTop.coe_lt_coe.2 (lex_sub_pos hlt)

end ValuedSolution

end Counting
