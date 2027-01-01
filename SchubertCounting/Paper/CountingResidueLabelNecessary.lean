module

public import SchubertCounting.Paper.CountingResidueAnchorMinimum
public import SchubertCounting.Paper.CountingResidueLabelCount

/-! # Necessity of the Cramer value tests for a realized label -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
local notation "σ" => Fin (numParams a a' z)

/-- Every solution in a label's prescribed value fiber forces the anchor determinant
to be nonzero and the distinguished Cramer term to be uniquely least. -/
theorem label_consistent_at_of_chart_fiber
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j))
    (q : LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r) :
    LabelConsistentAt (k := k) ν L hL T r := by
  classical
  let W (i : σ) := val0 ν (q.val i)
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  let J := anchorRows z L
  let D := anchorDetOver a a' z k L
  let g (e : LowerPos n) := T e.row e.col
  let hq := q.property.1
  have hValues (i : σ) : val0 ν (q.val i) = val0 ν (r i) := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν (hq.1 i), coe_val0 ν (hr i)]
    exact q.property.2 i
  have hRow (e : LowerPos n) : ω e - ω (L.anchor e) = ∑ j, L.row e j • W j := by
    simpa only [W, ω, hValues] using hCarry e
  have hInd : LinearIndependent ℚ (Sum.elim (ω ∘ J) W) :=
    Label.anchorParamValues_independent hL ω W hω hRow
  have hW : LinearIndependent ℚ W := hInd.comp Sum.inr Sum.inr_injective
  have hWr : LinearIndependent ℚ (fun i => val0 ν (r i)) := funext hValues ▸ hW
  have hD : aeval q.val D ≠ 0 :=
    anchor_det_ne_of_chart_solution ν L hz hz' T hT hTn q.val hq hConst hInd
  have hDpoly : D ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hSame (P : MvPolynomial σ k) : ν (aeval r P) = ν (aeval q.val P) :=
    aeval_values_eq_of_generator_values_eq ν r q.val hr hq.1 hConst hWr hValues P
  have hRatios (p : LowerPos n) (j : AllowedPos z) :
      ν (labelCramerRatio k L T r p j) = ν (labelCramerRatio k L T q.val p j) := by
    simp only [labelCramerRatio, ν.map_mul, ν.map_div, hSame]
  have hRows := (chartSolution_iff_cramerOver hz hz' hT
    (fun i => hTn (LowerPos.mk i i le_rfl)) L hq.1 hD).mp hq
  have hAt (i : σ) :
      let p := L.nonAnchorAt hL.card_nonAnchor i
      ν (labelCramerRatio k L T q.val p (labelCol hL p)) = 0 ∧
        ∀ j, j ≠ labelCol hL p → 0 < ν (labelCramerRatio k L T q.val p j) := by
    let p := L.nonAnchorAt hL.card_nonAnchor i
    let c (j : AllowedPos z) := aeval q.val (cramerNumOver a a' z k L p j) / aeval q.val D
    have hNot : p ∉ Set.range J := by
      rintro ⟨j, hj⟩
      exact L.anchor_nonAnchorAt_ne hL.card_nonAnchor i
        ((congrArg L.anchor hj).symm.trans ((anchor_anchorRows hL.card_anchor j).trans hj))
    have hSum : ∑ j, c j * g (J j) = g p := by
      apply mul_right_cancel₀ hD
      rw [Finset.sum_mul, mul_comm (g p)]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (hRows p hNot).symm
      change (aeval q.val (cramerNumOver a a' z k L p j) / aeval q.val D) * g (J j) *
        aeval q.val D = _
      rw [mul_right_comm, div_mul_cancel₀ _ hD]
    have hc (j : AllowedPos z) : c j ∈ IntermediateField.adjoin k (Set.range q.val) :=
      (IntermediateField.mem_adjoin_range_iff k q.val (c j)).mpr
        ⟨cramerNumOver a a' z k L p j, D, rfl⟩
    have hCoset : val0 ν (g p) - val0 ν ((g ∘ J) (labelCol hL p)) ∈
        Submodule.span ℚ (Set.range W) := by
      change ω p - ω (J (labelCol hL p)) ∈ _
      rw [show J (labelCol hL p) = L.anchor p from anchorRows_labelCol hL p, hRow p]
      apply Submodule.sum_mem
      intro j _
      simpa only [Int.cast_smul_eq_zsmul] using
        (Submodule.span ℚ (Set.range W)).smul_mem (L.row p j : ℚ)
          (Submodule.subset_span (Set.mem_range_self j))
    obtain ⟨hu, ho⟩ := normalized_anchor_sum_values ν q.val (g ∘ J) hq.1
      (fun j => hTn (J j)) hConst hInd (hTn p) (labelCol hL p) hCoset c hc hSum
    have hNorm (f : AllowedPos z) : labelCramerRatio k L T q.val p f = (c f * g (J f)) / g p := by
      change (g (J f) / g p) * c f = _
      rw [div_mul_eq_mul_div, mul_comm (g (J f))]
    change ν (labelCramerRatio k L T q.val p (labelCol hL p)) = 0 ∧
      ∀ f, f ≠ labelCol hL p → 0 < ν (labelCramerRatio k L T q.val p f)
    exact ⟨by rw [hNorm]; exact hu, fun f hf => by rw [hNorm]; exact ho f hf⟩
  refine ⟨hDpoly, fun i => (hRatios _ _).trans (hAt i).1, ?_⟩
  intro i j
  let p := L.nonAnchorAt hL.card_nonAnchor i
  change j ≠ labelCol hL p → 0 < ν (labelCramerRatio k L T r p j)
  intro hj
  rw [hRatios]
  exact (hAt i).2 j hj

end Counting
