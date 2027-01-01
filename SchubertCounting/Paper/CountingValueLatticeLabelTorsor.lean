module

public import SchubertCounting.Paper.CountingValueLatticeNormalizedTorsor
public import SchubertCounting.Paper.CountingValueLatticeTorsor
public import SchubertCounting.Paper.CountingValueLatticeRamify
public import SchubertCounting.Paper.CountingResidueLabelNecessary

/-! # The residue-ratio action of the ramification characters -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA IsLocalRing MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K Γ : Type} [Field k] [Field K]
  [Algebra k K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
variable (ν : AddValuation K (WithTop Γ))
local notation "σ" => Fin (numParams a a' z)
local notation "O" => ν.toValuation.valuationSubring
local notation "κ" => ResidueField O

/-- All solutions in a label value fiber have the same value group. -/
theorem label_fiber_value_lattice (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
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
    let g (e : LowerPos n) := T e.row e.col
    let ω (e : LowerPos n) := val0 ν (g e)
    let W (i : σ) := val0 ν (r i)
    fieldValueLattice ν (AddMonoidHom.id Γ)
      (IntermediateField.adjoin k (Set.range (Sum.elim g q.val))) =
      AddSubgroup.closure (Set.range (Label.anchorParamValues z L ω W)) := by
  intro g ω W
  have hq := q.property.1
  have hW (i : σ) : val0 ν (q.val i) = W i := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν (hq.1 i)]
    change ν (q.val i) = ↑(val0 ν (r i))
    rw [coe_val0 ν (hr i)]
    exact q.property.2 i
  have hRow (e : LowerPos n) : ω e - ω (L.anchor e) = ∑ j, L.row e j • val0 ν (q.val j) := by
    simpa only [hW] using hCarry e
  have hInd := Label.anchorParamValues_independent hL ω _ hω hRow
  have hD := anchor_det_ne_of_chart_solution ν L hz hz' T hT hTn q.val hq hConst hInd
  rw [aeval_anchorDetOver] at hD
  obtain ⟨-, s, hs⟩ := (chartSolution_iff hz hz' hT (fun i => hTn (LowerPos.mk i i le_rfl))).mp hq
  rw [chart_field_value_lattice ν (AddMonoidHom.id Γ) hConst hL g q.val s hs hD hTn hq.1 hω hRow]
  simp only [AddMonoidHom.id_apply, hW, ω]

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem exists_normalized_residue_data
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j))
    (hC : LabelConsistentAt (k := k) ν L hL T r) :
    ∃ (E : σ → MvPolynomial σ O) (lo hi : σ → σ →₀ ℕ) (u : σ → κˣ),
      (∀ i, (E i).map (residue O) = monomial (lo i) 1 - monomial (hi i) (u i : κ)) ∧
      (∀ i, ordinaryLaurentExponent (hi i) = ordinaryLaurentExponent (lo i) + L.exponentMatrix i) ∧
      (∀ x : σ → Oˣ, ChartSolution a a' z T (fun j => r j * (↑(x j) : O)) ↔
        ∀ i, eval (fun j => (x j : O)) (E i) = 0) := by
  let W (i : σ) := val0 ν (r i)
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  have hInd := Label.anchorParamValues_independent hL ω W hω hCarry
  have hi : LinearIndependent ℚ W := hInd.comp Sum.inr Sum.inr_injective
  have hN (i : σ) : let p := L.nonAnchorAt hL.card_nonAnchor i
      cramerNumOver a a' z k L p (labelCol hL p) ≠ 0 := by
    let p := L.nonAnchorAt hL.card_nonAnchor i
    change cramerNumOver a a' z k L p (labelCol hL p) ≠ 0
    intro h
    have hu : ν (labelCramerRatio k L T r p (labelCol hL p)) = 0 := hC.ratio_anchor i
    rw [labelCramerRatio, show cramerNumOver a a' z k L p (labelCol hL p) = 0 from h,
      map_zero, zero_div, mul_zero, ν.map_zero] at hu
    exact WithTop.top_ne_zero hu
  obtain ⟨E, lo, hi', u, hTerms, hMin, _, hChart⟩ :=
    exists_normalized_label_system (a := a) (a' := a')
      (z := z) ν L hL hz hz' T hT hTn r hr hConst hi
      hC.anchorDet_ne hN hC.ratio_anchor hC.ratio_other
  have hExp :=
    normalized_label_exponents (a := a) (a' := a') (z := z) ν L hL T hTn r hr hConst hi hCarry
    lo hi' hC.ratio_anchor hMin
  exact ⟨E, lo, hi', u, hTerms, hExp, fun x => (hChart x).2⟩

private theorem exists_label_residue_equiv_at_solution
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z) (hA : (L.exponentMatrix.det : κ) ≠ 0)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hBase : ChartSolution a a' z T r)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j)) :
    let Fiber := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r
    let base : Fiber := ⟨r, hBase, fun _ => rfl⟩
    ∃ e : Fiber ≃ Label.ExponentKernel L κ,
      ∀ q, (e q : σ → κˣ) = labelFiberResidueRatio ν.toValuation base q := by
  intro Fiber base
  have hr := hBase.1
  have hC : LabelConsistentAt (k := k) ν L hL T r :=
    label_consistent_at_of_chart_fiber (a := a) (a' := a') (z := z)
      ν L hL hz hz' T hT hTn hω r hr hConst hCarry base
  obtain ⟨E, lo, hi, u, hTerms, hExp, hChart⟩ :=
    exists_normalized_residue_data ν L hL hz hz' T hT hTn hω r hr hConst hCarry hC
  exact exists_normalized_label_residue_equiv ν.toValuation L hA T r hBase E lo hi u hTerms
    hExp hChart

/-- Tame reduction identifies a realized label fiber with the homogeneous roots with
any chosen solution as the reference for the ratios. -/
theorem exists_label_fiber_residue_equiv (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hA : (L.exponentMatrix.det : κ) ≠ 0)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j)) :
    let Fiber := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r
    ∀ base : Fiber, ∃ e : Fiber ≃ Label.ExponentKernel L κ,
      ∀ q, (e q : σ → κˣ) = labelFiberResidueRatio ν.toValuation base q := by
  intro Fiber base
  let r₀ := base.val
  have h₀ := base.property.1
  have hr₀ := h₀.1
  let Fiber₀ := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r₀
  let base₀ : Fiber₀ := ⟨r₀, h₀, fun _ => rfl⟩
  have hW (j : σ) : val0 ν (r₀ j) = val0 ν (r j) := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν (hr₀ j), coe_val0 ν (hr j)]
    exact base.property.2 j
  have hCarry₀ (e : LowerPos n) : val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r₀ j) := by
    simpa only [hW] using hCarry e
  obtain ⟨e, he⟩ := exists_label_residue_equiv_at_solution ν L hL hA hz hz'
    T hT hTn hω r₀ h₀ hConst hCarry₀
  let recenter : Fiber ≃ Fiber₀ :=
    { toFun := fun q => ⟨q.val, q.property.1, fun i =>
        (q.property.2 i).trans (base.property.2 i).symm⟩
      invFun := fun q => ⟨q.val, q.property.1, fun i =>
        (q.property.2 i).trans (base.property.2 i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨recenter.trans e, fun q => ?_⟩
  change (e (recenter q) : σ → κˣ) = _
  rw [he]
  funext i
  change Units.map (residue O : O →* κ) (labelFiberRatioUnit ν.toValuation base₀ (recenter q) i) =
    Units.map (residue O : O →* κ) (labelFiberRatioUnit ν.toValuation base q i)
  apply congrArg (Units.map (residue O : O →* κ))
  apply Units.ext
  apply Subtype.ext
  exact (labelFiberRatioUnit_coe ν.toValuation base₀ (recenter q) i).trans
    (labelFiberRatioUnit_coe ν.toValuation base q i).symm

end Counting
