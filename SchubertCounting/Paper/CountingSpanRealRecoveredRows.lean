module

public import SchubertCounting.Paper.CountingSpanRealAnchors
public import SchubertCounting.Paper.CountingFormulaLabel

/-! # Recovering the bounded exponent rows of a real-valued chart point
-/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {K : Type*} [Field K] [Algebra ℂ K]
variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "σ" => Fin (numParams a a' z)

namespace RealValuedSolution

variable {ν : AddValuation K (WithTop ℝ)} {ω : LowerPos n → ℝ}
variable (S : RealValuedSolution (a := a) (a' := a') (z := z) ν ω)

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
      realPolyValue S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) + ω (S.canon e) =
        realPolyValue S.W (anchorDet a a' z S.cosetLabel) + ω e ∧
      ∀ f, f ≠ anchorCol hc e → cramerNum a a' z S.cosetLabel e f ≠ 0 →
        realPolyValue S.W (anchorDet a a' z S.cosetLabel) + ω e <
          realPolyValue S.W (cramerNum a a' z S.cosetLabel e f) +
          ω (anchorRows z S.cosetLabel f) := by
  obtain ⟨f₀, h0, hv, hlt⟩ := S.exists_lowest_column _ (anchorRows_distinct hc) e
  have hv' : realPolyValue S.W (cramerNum a a' z S.cosetLabel e f₀) +
      ω (anchorRows z S.cosetLabel f₀) =
        realPolyValue S.W (anchorDet a a' z S.cosetLabel) + ω e := hv
  have hco : S.SameCoset e (anchorRows z S.cosetLabel f₀) := by
    have : ω e - ω (anchorRows z S.cosetLabel f₀) =
        realPolyValue S.W (cramerNum a a' z S.cosetLabel e f₀) -
          realPolyValue S.W (anchorDet a a' z S.cosetLabel) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, ← hv', add_comm]
    rw [SameCoset, this]
    exact Submodule.sub_mem _ (genericMonomialWeight_mem_span _ _)
      (genericMonomialWeight_mem_span _ _)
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
  fun i => (realLowExp S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) i : ℤ) -
    (realLowExp S.W (anchorDet a a' z S.cosetLabel) i : ℤ)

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
  have h1 : realLowExp S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) i ≤
      Fintype.card (AllowedPos z) := by
    refine (monomial_le_degreeOf i (realLowExp_mem S.W h0)).trans ?_
    rw [cramerNum_eq_det]
    exact degreeOf_det_rows_le a a' z _ i
  have h2 : realLowExp S.W (anchorDet a a' z S.cosetLabel) i ≤ Fintype.card (AllowedPos z) :=
    (monomial_le_degreeOf i (realLowExp_mem S.W (anchorDet_ne_zero hc))).trans
      (degreeOf_det_rows_le a a' z _ i)
  simp only [labelRow]
  rw [abs_le]
  constructor <;> omega


variable {τ : LowerPos n → Fin b → ℚ} {ψ : (Fin b → ℚ) →ₗ[ℚ] ℝ}
variable {U : Fin (numParams a a' z) → Fin b → ℚ}

omit hc in
/-- Translating a weighted exponent commutes with evaluating the exponent on the
translated parameter values. -/
theorem map_weightedExponent (hU : ∀ i, S.W i = ψ (U i)) (m : σ →₀ ℕ) :
    ψ (expVal U m) = genericMonomialWeight S.W m := by
  rw [expVal, map_sum]
  change _ = m.sum (fun i k => k • S.W i)
  rw [Finsupp.sum_fintype m (fun i (k : ℕ) => k • S.W i) (fun i => zero_nsmul (S.W i))]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Nat.cast_smul_eq_nsmul, hU i]

/-- The recovered exponent rows give the anchor differences in the original coordinates. -/
theorem rowVal_labelRow (hψ : Function.Injective ψ) (hU : ∀ i, S.W i = ψ (U i))
    (hω : ∀ e, ω e = ψ (τ e)) (e : LowerPos n) :
    rowVal U (labelRow hc e) = τ e - τ (S.canon e) := by
  apply hψ
  have hrow : labelRow hc e = (fun i => (realLowExp S.W (cramerNum a a' z S.cosetLabel e
      (anchorCol hc e)) i : ℤ)) - fun i => (realLowExp S.W (anchorDet a a' z S.cosetLabel) i : ℤ) :=
    rfl
  rw [hrow, rowVal_sub, map_sub, ← expVal_eq_rowVal, ← expVal_eq_rowVal,
    map_weightedExponent (S := S) hU,
    map_weightedExponent (S := S) hU, map_sub, ← hω, ← hω]
  change realPolyValue S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) -
    realPolyValue S.W (anchorDet a a' z S.cosetLabel) = ω e - ω (S.canon e)
  linarith [(lowest_anchorCol hc e).2.1]

/-- Independence of the anchor differences makes the recovered exponent matrix nonsingular. -/
theorem det_exponentMatrix_solutionLabel (hτ : LinearIndependent ℚ τ)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hRow : ∀ e, rowVal U (labelRow hc e) = τ e - τ (S.canon e)) :
    (solutionLabel hc).exponentMatrix.det ≠ 0 := by
  have hcard := card_nonAnchor_solutionLabel hc hdim
  intro h0
  obtain ⟨v, hv, hvP⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hind := (solutionLabel hc).linearIndependent_anchorDiff_of hcard S.canon_canon hτ
  have hrow : ∀ k, (solutionLabel hc).anchorDiff τ hcard k =
      rowVal U ((solutionLabel hc).exponentMatrix k) := by
    intro k
    simp only [Label.anchorDiff, Label.exponentMatrix, hcard, ↓reduceDIte]
    exact (hRow _).symm
  have hsum : ∑ k, (v k : ℚ) • (solutionLabel hc).anchorDiff τ hcard k = 0 := by
    rw [Finset.sum_congr rfl fun k _ => by rw [hrow k], ValuedSolution.sum_smul_rowVal, hvP]
    simp [rowVal]
  have hz := Fintype.linearIndependent_iff.1 hind _ hsum
  exact hv (funext fun k => by exact_mod_cast hz k)

/-- The recovered partition and the bounded rows satisfy the label axioms. -/
theorem isLabel_solutionLabel (hτ : LinearIndependent ℚ τ)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hRow : ∀ e, rowVal U (labelRow hc e) = τ e - τ (S.canon e)) :
    (solutionLabel hc).IsLabel z where
  anchor_le e := S.canon_le (S.sameCoset_refl e)
  anchor_anchor := S.canon_canon
  card_anchor := hc
  card_nonAnchor := card_nonAnchor_solutionLabel hc hdim
  row_anchor _ he := labelRow_anchor hc he
  row_bound := labelRow_bound hc
  det_ne := det_exponentMatrix_solutionLabel hc hτ hdim hRow

/-- The recovered label's equations have the original chart's parameter values. -/
theorem values_solutionLabel (hτ : LinearIndependent ℚ τ)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hRow : ∀ e, rowVal U (labelRow hc e) = τ e - τ (S.canon e)) :
    (solutionLabel hc).values τ = U :=
  (Label.values_unique (isLabel_solutionLabel hc hτ hdim hRow) τ fun e _ => hRow e).symm

end RealValuedSolution

end Counting
