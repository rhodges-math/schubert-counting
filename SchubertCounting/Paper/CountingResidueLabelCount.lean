module

public import SchubertCounting.Paper.CountingResidueChartRigidity
public import SchubertCounting.Paper.CountingResidueLabelFiber
public import SchubertCounting.Paper.CountingResidueLabelExponent

/-! # Counting chart points carrying a consistent label -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
local notation "σ" => Fin (numParams a a' z)

/-- Consistency of the label at its prescribed tuple of values over the selected
coefficient field. The leading coefficient in each nonanchor row is the distinguished
Cramer ratio, and all other ratios lie in the valuation maximal ideal. -/
structure LabelConsistentAt (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z))
    (hL : L.IsLabel z) (T : Matrix (Fin n) (Fin n) K) (r : σ → K) : Prop where
  anchorDet_ne : anchorDetOver a a' z k L ≠ 0
  ratio_anchor : ∀ i : σ, let p := L.nonAnchorAt hL.card_nonAnchor i
    ν (labelCramerRatio k L T r p (labelCol hL p)) = 0
  ratio_other : ∀ (i : σ) (j : AllowedPos z), let p := L.nonAnchorAt hL.card_nonAnchor i
    j ≠ labelCol hL p → 0 < ν (labelCramerRatio k L T r p j)

variable [IsAlgClosed k] [IsAlgClosed K]

/-- The chart solutions in the value fiber of a consistent label have cardinality its
determinant weight, in arbitrary characteristic and for any valuation rank. -/
theorem card_label_fiber_of_consistent_at
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j))
    (hC : LabelConsistentAt (k := k) ν L hL T r) :
    Nat.card (LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T r) = L.weight := by
  let W (i : σ) := val0 ν (r i)
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  have hInd := Label.anchorParamValues_independent hL ω W hω hCarry
  have hW : LinearIndependent ℚ W := hInd.comp Sum.inr Sum.inr_injective
  have hTalg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col) :=
    algebraicIndependent_of_indep_values ν _ hTn hConst hω
  have hN (i : σ) : let p := L.nonAnchorAt hL.card_nonAnchor i
      cramerNumOver a a' z k L p (labelCol hL p) ≠ 0 := by
    let p := L.nonAnchorAt hL.card_nonAnchor i
    change cramerNumOver a a' z k L p (labelCol hL p) ≠ 0
    intro h
    have hu : ν (labelCramerRatio k L T r p (labelCol hL p)) = 0 := hC.ratio_anchor i
    rw [labelCramerRatio, show cramerNumOver a a' z k L p (labelCol hL p) = 0 from h,
      map_zero, zero_div, mul_zero, ν.map_zero] at hu
    exact WithTop.top_ne_zero hu
  obtain ⟨E, d, m, u, hTerms, hMin, hEval, hChart⟩ :=
    exists_normalized_label_system ν L hL hz hz' T hT hTn r hr hConst hW
      hC.anchorDet_ne hN hC.ratio_anchor hC.ratio_other
  obtain ⟨_, -, -, hD, -⟩ := monomial_reduction_independent ν r _ hC.anchorDet_ne hr hConst hW
  have hExp := normalized_label_exponents ν L hL T hTn r hr hConst hW hCarry
    d m hC.ratio_anchor hMin
  have hRigidity := normalized_label_integral_dual_unique ν.toValuation L hL hz hz' hdim
    hdimThird T hT hTn hTalg r hr E hD hEval hChart
  exact card_normalized_label_fiber ν.toValuation L hL T r hr E d m u hTerms hExp
    (fun x => (hChart x).2) hRigidity

end Counting
