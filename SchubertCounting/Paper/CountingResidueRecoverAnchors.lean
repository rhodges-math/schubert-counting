module

public import SchubertCounting.Paper.CountingResidueRecoverCosets

/-! # The number and independence of the anchor cosets at a chart solution -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix Submodule

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {Γ k K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [Field k] [Field K] [Algebra k K]
local notation "σ" => Fin (numParams a a' z)

/-- The coset partition, with zero rows before recovery of the exponent matrix. -/
noncomputable def valueCosetLabel (ω : LowerPos n → Γ) (W : Fin d → Γ) : Label n d :=
  ⟨cosetAnchor ω W, 0⟩

/-- For the incidence system of a chart solution, the rational parameter field
spans the anchor entries with at most as many generators as incidence columns. -/
theorem cosetAnchors_card_le_allowed (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ r c, r < c → T r c = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0) (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i))) :
    (cosetAnchors (fun e : LowerPos n => val0 ν (T e.row e.col)) (fun i => val0 ν (q i))).card ≤
      Fintype.card (AllowedPos z) := by
  classical
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  let W (i : σ) := val0 ν (q i)
  let A := cosetAnchors ω W
  let F := IntermediateField.adjoin k (Set.range q)
  let qF (i : σ) : F := ⟨q i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  let M := paramMatrix a a' z qF
  let g (j : A) := T j.val.row j.val.col
  have hCoset (i j : A) (h : val0 ν (g i) - val0 ν (g j) ∈ span ℚ (Set.range W)) : i = j := by
    change LabelSameCoset ω W i.val j.val at h
    exact Subtype.ext (((mem_cosetAnchors ω W).mp i.property).symm.trans
      ((cosetAnchor_eq ω W h).trans ((mem_cosetAnchors ω W).mp j.property)))
  have hA : LinearIndependent F g :=
    anchor_independent_of_distinct_cosets ν q g hq.1 (fun e => hTn e.val) hConst hW hCoset
  obtain ⟨-, s, hs⟩ := (chartSolution_iff hz hz' hT (fun i => hTn (LowerPos.mk i i le_rfl))).mp hq
  have hM : M.map (algebraMap F K) = paramMatrix a a' z q := by
    change (paramMatrix a a' z qF).map (algebraMap F K) = _
    rw [paramMatrix_map]
    rfl
  let U := span F (Set.range g)
  let V := span F (Set.range s)
  let _ : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range s)
  have hSpan : U ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, rfl⟩
    change T e.val.row e.val.col ∈ V
    rw [hs e.val, ← hM]
    change (∑ j, M e.val j • s j) ∈ V
    exact V.sum_mem fun j _ => V.smul_mem _ (subset_span (Set.mem_range_self j))
  have hDim := Submodule.finrank_mono hSpan
  rw [finrank_span_eq_card hA, Fintype.card_coe] at hDim
  exact hDim.trans (finrank_range_le_card s)

/-- The recovered coset partition has the required number of anchors, and their
values together with the chart parameter values are rationally independent. -/
theorem chartSolution_cosetLabel_anchors (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ r c, r < c → T r c = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i))) :
    let ω := fun e : LowerPos n => val0 ν (T e.row e.col)
    let W := fun i => val0 ν (q i)
    let L := valueCosetLabel ω W
    Fintype.card L.Anchor = Fintype.card (AllowedPos z) ∧
      LinearIndependent ℚ (Sum.elim (ω ∘ anchorRows z L) W) := by
  classical
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  let W (i : σ) := val0 ν (q i)
  let L := valueCosetLabel ω W
  let A := cosetAnchors ω W
  have hLower := card_le_card_cosetAnchors_add ω W hω
  have hUpper := cosetAnchors_card_le_allowed ν hz hz' T hT hTn q hq hConst hW
  have hCard : A.card = Fintype.card (AllowedPos z) := by
    change _ ≤ A.card + _ at hLower
    change A.card ≤ _ at hUpper
    rw [Fintype.card_fin, show Fintype.card (LowerPos n) = numLower n from rfl] at hLower
    omega
  have hL : Fintype.card L.Anchor = Fintype.card (AllowedPos z) :=
    (Fintype.card_of_subtype A fun e => mem_cosetAnchors ω W).trans hCard
  let s (x : A ⊕ σ) := Sum.elim (fun j : A => ω j.val) W x
  have hS : Fintype.card (A ⊕ σ) = Fintype.card (LowerPos n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hCard, hdim]
    rfl
  have hSpan (e : LowerPos n) : ω e ∈ span ℚ (Set.range s) := by
    let j : A := ⟨cosetAnchor ω W e, (mem_cosetAnchors ω W).mpr (cosetAnchor_fixed ω W e)⟩
    have hA : ω j.val ∈ span ℚ (Set.range s) := subset_span (Set.mem_range_self (Sum.inl j))
    have hU : span ℚ (Set.range W) ≤ span ℚ (Set.range s) :=
      span_mono (by rintro x ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩)
    have hD := hU (LabelSameCoset.symm ω W (cosetAnchor_same ω W e))
    rw [show ω e = ω j.val + (ω e - ω j.val) by abel]
    exact Submodule.add_mem _ hA hD
  have hInd := (span_eq_of_containing_independent hω hS.le hSpan).2.1
  let j (f : AllowedPos z) : A :=
    ⟨anchorRows z L f, (mem_cosetAnchors ω W).mpr (anchor_anchorRows hL f)⟩
  have hj : Function.Injective j := fun _ _ h =>
    anchorRows_injective hL (congrArg Subtype.val h)
  refine ⟨hL, ?_⟩
  have h := hInd.comp (Sum.map j (id : σ → σ)) (Sum.map_injective.mpr ⟨hj, Function.injective_id⟩)
  change LinearIndependent ℚ (s ∘ Sum.map j id) at h
  have hMap : s ∘ Sum.map j id = Sum.elim (ω ∘ anchorRows z L) W := by
    funext i
    cases i <;> rfl
  exact hMap ▸ h

end Counting
