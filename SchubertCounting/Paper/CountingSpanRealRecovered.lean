module

public import SchubertCounting.Paper.CountingSpanRealRecoveredRows

/-! # A real-valued chart point determines a unique consistent label -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {K : Type*} [Field K] [Algebra ℂ K]
variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {τ : LowerPos n → Fin b → ℚ} {δ : ℝ}

local notation "σ" => Fin (numParams a a' z)

namespace RealValuedSolution

variable {ν : AddValuation K (WithTop ℝ)} {ω : LowerPos n → ℝ}
variable {S : RealValuedSolution (a := a) (a' := a') (z := z) ν ω}
variable {ψ : (Fin b → ℚ) →ₗ[ℚ] ℝ} {U : Fin (numParams a a' z) → Fin b → ℚ}
variable (hc : Fintype.card S.cosetLabel.Anchor = Fintype.card (AllowedPos z))

/-- The recovered label is consistent for the real graph-entry tests. -/
theorem realConsistent_solutionLabel (hL : (solutionLabel hc).IsLabel z)
    (hω : ∀ e, ω e = realPriority δ b (τ e))
    (hW : ∀ i, S.W i = realPriority δ b ((solutionLabel hc).values τ i)) :
    RealLabelConsistent a a' z δ τ (solutionLabel hc) := by
  have hPoly (P : MvPolynomial σ ℂ) :
      realLabelPolyValue δ ((solutionLabel hc).values τ) P = realPolyValue S.W P := by
    rw [← realPolyValue_eq_gauss S.W P, realLabelPolyValue, funext hW]
  refine ⟨by rw [anchorDet_solutionLabel]; exact anchorDet_ne_zero hc,
    fun e f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · rw [anchorRows_solutionLabel] at hf
    have hfe : f = anchorCol hc e :=
      anchorRows_injective hc (hf.trans (anchorRows_anchorCol hc e).symm)
    subst hfe
    obtain ⟨h0, he, -⟩ := lowest_anchorCol hc e
    simp only [realLabelHatValue, cramerNum_solutionLabel, anchorDet_solutionLabel,
      anchorRows_solutionLabel, h0, ↓reduceIte, monoVal_eq hL, anchorRows_anchorCol hc e,
      hPoly, ← hω]
    have h :
        realPolyValue S.W (cramerNum a a' z S.cosetLabel e (anchorCol hc e)) -
          realPolyValue S.W (anchorDet a a' z S.cosetLabel) + ω (S.canon e) - ω e = 0 := by
      linarith
    rw [h]
    rfl
  · rw [anchorRows_solutionLabel] at hf
    have hfe : f ≠ anchorCol hc e := fun h => hf (by
      rw [h, anchorRows_anchorCol hc e]; rfl)
    by_cases hN : cramerNum a a' z S.cosetLabel e f = 0
    · simp only [realLabelHatValue, cramerNum_solutionLabel, hN, ↓reduceIte]
      exact WithTop.coe_lt_top 0
    · have hlt := (lowest_anchorCol hc e).2.2 f hfe hN
      simp only [realLabelHatValue, cramerNum_solutionLabel, anchorDet_solutionLabel,
        anchorRows_solutionLabel, hN, ↓reduceIte, monoVal_eq hL, hPoly, ← hω]
      apply WithTop.coe_lt_coe.mpr
      linarith

/-- Any label with the solution's values puts each target position in its anchor's coset. -/
theorem sameCoset_anchor_of_values {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
    (hω : ∀ e, ω e = ψ (τ e)) (hValues : ∀ i, S.W i = ψ (L.values τ i)) (e : LowerPos n) :
    S.SameCoset e (L.anchor e) := by
  by_cases he : L.anchor e = e
  · rw [he]
    exact S.sameCoset_refl e
  · unfold SameCoset
    rw [hω e, hω (L.anchor e), ← map_sub, ← Label.rowVal_values hL τ he, rowVal, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, ← hValues]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Any label giving the solution's values has its canonical anchors and recovered rows. -/
theorem eq_solutionLabel (hω : LinearIndependent ℚ ω) (hτ : LinearIndependent ℚ τ)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hψ : Function.Injective ψ) (hPriorities : ∀ e, ω e = ψ (τ e))
    (hU : ∀ i, S.W i = ψ (U i))
    (hRow : ∀ e, rowVal U (labelRow hc e) = τ e - τ (S.canon e))
    {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
    (hValues : ∀ i, S.W i = ψ (L.values τ i)) :
    L = solutionLabel hc := by
  have hco := sameCoset_anchor_of_values hL hPriorities hValues
  let φ : L.Anchor → S.canonSet := fun x => ⟨S.canon x.1, S.mem_canonSet.2 (S.canon_canon _)⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc'⟩
    refine ⟨⟨L.anchor c, hL.anchor_anchor c⟩, Subtype.ext ?_⟩
    show S.canon (L.anchor c) = c
    rw [← S.canon_eq (hco c), S.mem_canonSet.1 hc']
  have hinj : Function.Injective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, by
      rw [hL.card_anchor, Fintype.card_coe, S.card_canon hω hdim]⟩ |>.1
  have hanc : ∀ e, L.anchor e = S.canon e := by
    intro e
    have h1 : L.anchor e = L.anchor (S.canon e) := by
      have := @hinj ⟨L.anchor e, hL.anchor_anchor e⟩ ⟨L.anchor (S.canon e),
        hL.anchor_anchor _⟩ (Subtype.ext (by
          show S.canon (L.anchor e) = S.canon (L.anchor (S.canon e))
          rw [← S.canon_eq (hco e), ← S.canon_eq (hco (S.canon e)), S.canon_canon]))
      exact congrArg Subtype.val this
    rw [h1]
    refine le_antisymm (hL.anchor_le _) ?_
    have h2 := S.canon_le (S.sameCoset_symm (hco (S.canon e)))
    rwa [S.canon_canon] at h2
  have hv : L.values τ = U := funext fun i => hψ ((hValues i).symm.trans (hU i))
  have hi : LinearIndependent ℚ U := hv ▸ Label.linearIndependent_values hL hτ
  have hrow : ∀ e, L.row e = labelRow hc e := by
    intro e
    by_cases he : S.canon e = e
    · rw [hL.row_anchor e (by rw [hanc, he]), labelRow_anchor hc he]
    · apply rowVal_injective hi
      rw [hRow, ← hv, Label.rowVal_values hL τ (by rwa [hanc]), hanc]
  cases L with
  | mk anchor row =>
    simp only [solutionLabel, Label.mk.injEq]
    exact ⟨funext hanc, funext hrow⟩

/-- Recover the unique consistent label from the values at a chart point. -/
theorem existsUnique_realLabel
    (S : RealValuedSolution (a := a) (a' := a') (z := z) ν (realPriority δ b ∘ τ))
    (hδ : Transcendental ℚ δ) (hτ : LinearIndependent ℚ τ)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hSpan : Set.range S.W ⊆ Submodule.span ℚ (Set.range (realPriority δ b ∘ τ)))
    (hCompare : ∀ L ∈ labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z)),
      RealLabelConsistent a a' z δ τ L ↔ IsConsistent a a' z τ L) :
    ∃! L, L ∈ consistentLabels a a' z τ ∧
      ∀ i, S.W i = realPriority δ b (L.values τ i) := by
  let ψ := realPriority δ b
  have hψ := realPriority_injective hδ b
  have hInd : LinearIndependent ℚ (ψ ∘ τ) := hτ.map' ψ (LinearMap.ker_eq_bot.mpr hψ)
  have hRange : Submodule.span ℚ (Set.range (ψ ∘ τ)) ≤ LinearMap.range ψ :=
    Submodule.span_le.mpr (by rintro x ⟨e, rfl⟩; exact ⟨τ e, rfl⟩)
  have hEx (i : σ) : ∃ u, ψ u = S.W i := hRange (hSpan (Set.mem_range_self i))
  choose U hU using hEx
  have hU' (i) : S.W i = ψ (U i) := (hU i).symm
  let hc := S.card_anchor_cosetLabel hInd hdim
  have hRows := rowVal_labelRow hc hψ hU' (τ := τ) (fun _ => rfl)
  have hL := isLabel_solutionLabel hc hτ hdim hRows
  have hW := values_solutionLabel hc hτ hdim hRows
  have hValues (i : σ) : S.W i = ψ ((solutionLabel hc).values τ i) := by rw [hW]; exact hU' i
  have hReal := realConsistent_solutionLabel hc hL (τ := τ) (δ := δ) (fun _ => rfl) hValues
  have hCons := (hCompare _ (mem_labelCandidates hL.row_bound)).mp hReal
  refine ⟨solutionLabel hc, ⟨(mem_consistentLabels _ _ _ τ).mpr ⟨hL, hCons⟩, hValues⟩, ?_⟩
  rintro L ⟨hMem, hValue⟩
  exact eq_solutionLabel hc hInd hτ hdim hψ (fun _ => rfl) hU' hRows
    ((mem_consistentLabels _ _ _ τ).mp hMem).1 hValue

end RealValuedSolution

end Counting
