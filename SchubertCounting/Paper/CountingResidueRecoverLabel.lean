module

public import SchubertCounting.Paper.CountingResidueRecoverRows
public import SchubertCounting.Paper.CountingResidueRecoverDet
public import SchubertCounting.Paper.CountingResidueLabelNecessary

/-! # Recovery of the unique consistent label -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
local notation "σ" => Fin (numParams a a' z)

/-- A chart solution has a unique consistent carrying label exactly when its
parameter values are rationally independent. -/
theorem chartSolution_recovers_iff_independent
    (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    (∃! L : Label n (numParams a a' z), ∃ hL : L.IsLabel z,
      LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col)) (fun i => val0 ν (q i)) ∧
        LabelConsistentAt (k := k) ν L hL T q) ↔
      LinearIndependent ℚ (fun i => val0 ν (q i)) := by
  classical
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  let W (i : σ) := val0 ν (q i)
  constructor
  · rintro ⟨L, ⟨hL, hCarry, -⟩, -⟩
    exact (Label.anchorParamValues_independent hL ω W hω hCarry).comp Sum.inr Sum.inr_injective
  · intro hW
    let L₀ := valueCosetLabel ω W
    obtain ⟨hCard, hInd⟩ :=
      chartSolution_cosetLabel_anchors ν hz hz' hdim T hT hTn hω q hq hConst hW
    have hAnc (e : LowerPos n) : L₀.anchor (L₀.anchor e) = L₀.anchor e := cosetAnchor_fixed ω W e
    have hCoset (e : LowerPos n) : ω e - ω (L₀.anchor e) ∈ Submodule.span ℚ (Set.range W) :=
      LabelSameCoset.symm ω W (cosetAnchor_same ω W e)
    have hRows (e : LowerPos n) : ∃ row : σ → ℤ, (L₀.anchor e = e → row = 0) ∧
        (∀ i, |row i| ≤ Fintype.card (AllowedPos z)) ∧
          ω e - ω (L₀.anchor e) = ∑ j, row j • W j :=
      exists_recovered_exponent_row ν L₀ hCard hz hz' T hT hTn q hq hConst hInd e (hAnc e)
        (hCoset e)
    choose row hZero hBound hValue using hRows
    let L : Label n (numParams a a' z) := ⟨L₀.anchor, row⟩
    have hN : Fintype.card L.NonAnchor = numParams a a' z := by
      have h := Fintype.card_subtype_compl (fun e : LowerPos n => L.anchor e = e)
      change Fintype.card L.NonAnchor = numLower n - Fintype.card L.Anchor at h
      have h' : Fintype.card L.Anchor = Fintype.card (AllowedPos z) := hCard
      omega
    have hCarries : LabelCarriesValues L ω W := hValue
    have hL : L.IsLabel z :=
      ⟨fun e => cosetAnchor_le ω W (LabelSameCoset.refl ω W e), hAnc, hCard, hN,
        hZero, hBound, exponentMatrix_det_ne_of_carries L hN hAnc ω hω W hCarries⟩
    let x : LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T q := ⟨q, hq, fun _ => rfl⟩
    have hCons := label_consistent_at_of_chart_fiber ν L hL hz hz' T hT hTn hω
      q hq.1 hConst hCarries x
    refine ⟨L, ⟨hL, hCarries, hCons⟩, ?_⟩
    rintro L' ⟨hL', hCarry', -⟩
    exact label_eq_of_carries_same_values hL' hL ω W hω hCarry' hCarries

end Counting
