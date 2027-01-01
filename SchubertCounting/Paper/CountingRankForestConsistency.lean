module

public import SchubertCounting.Paper.CountingRankForestGraph
public import SchubertCounting.Paper.CountingIncidenceRowCoordinates
public import SchubertCounting.Paper.CountingResidueLabelCount

/-! # Consistency from the residue support of the anchored update system -/

@[expose] public section

namespace Counting.RankExample

open ForestReduction Incidence Matrix MvPolynomial

variable {n r : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K Γ : Type}
  [Field k] [Field K] [Algebra k K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- An anchored forest whose unscaled solutions give the chart incidence
outputs certifies the valued label. Scale factors need the prescribed values
of the target entries at the observed positions. -/
theorem labelConsistentAt_of_normalized_forest (ν : AddValuation K (WithTop Γ))
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (q : Fin (numParams a a' z) → K)
    (d : LowerPos n → K) (hd : ∀ e, d e ≠ 0)
    (hScale : ∀ e, ν (d e) = ν (T e.row e.col))
    (A : Matrix (Fin r) (Fin r) ν.toValuation.valuationSubring)
    (F : Traversal r (IsLocalRing.ResidueField ν.toValuation.valuationSubring))
    (hA : A.map (IsLocalRing.residue ν.toValuation.valuationSubring) = F.matrix)
    (root : AllowedPos z ↪ Fin r) (output : LowerPos n → Fin r)
    (hRoot : ∀ a, F.parent (root a) = root a)
    (hRootRow : ∀ (a : AllowedPos z) i, A (root a) i = if i = root a then 1 else 0)
    (hOut : ∀ a, output (anchorRows z L a) = root a)
    (hComponent : ∀ p, F.root (output p) = root (labelCol hL p))
    (hLift : ∀ (j : AllowedPos z) (y : Fin r → ν.toValuation.valuationSubring),
      A *ᵥ y = (fun i => if i = root j then 1 else 0) →
      ∃ s : AllowedPos z → K, ∀ e,
        (paramMatrix a a' z q *ᵥ s) e = d e * (y (output e) : K)) :
    LabelConsistentAt (k := k) ν L hL T q := by
  let C := paramMatrix a a' z q
  let I := anchorRows z L
  let B := C.submatrix I id
  obtain ⟨hB, hGraph⟩ := incidenceGraph_of_normalized_forest ν.toValuation.valuationSubring.subtype
    A F hA C I root output hRoot hRootRow hOut d hd hLift
  have hD : aeval q (anchorDetOver a a' z k L) = B.det := aeval_anchorDetOver L q
  have hD' : anchorDetOver a a' z k L ≠ 0 := fun h =>
    hB.ne_zero (hD.symm.trans (by rw [h, map_zero]))
  have hCoeff (p : LowerPos n) (j : AllowedPos z) :
      aeval q (cramerNumOver a a' z k L p j) / aeval q (anchorDetOver a a' z k L) =
        (C * B⁻¹) p j := by
    rw [aeval_cramerNumOver, hD, incidence_rowReplacement_det]
    exact (incidence_graphCoeff_eq_div C I hB.ne_zero p j).symm
  have hTest (p : LowerPos n) (j : AllowedPos z) :
      if j = labelCol hL p then ν (labelCramerRatio k L T q p j) = 0
      else 0 < ν (labelCramerRatio k L T q p j) := by
    obtain ⟨b, hValue, hSupport⟩ := hGraph p j
    have he : ν (b : K) = ν (labelCramerRatio k L T q p j) := by
      rw [show (b : K) = _ from hValue, labelCramerRatio, hCoeff, div_mul_eq_mul_div,
        mul_comm (T (I j).row (I j).col), ν.map_div, ν.map_div, ν.map_mul, ν.map_mul,
        hScale (I j), hScale p]
    have hUnitVal : IsUnit b ↔ ν (b : K) = 0 :=
      (Valuation.valuationSubring.integers ν.toValuation).isUnit_iff_valuation_eq_one
    have hValueZero : ν (b : K) = 0 ↔ j = labelCol hL p := by
      rw [← hUnitVal, ← IsLocalRing.residue_ne_zero_iff_isUnit, hSupport, hComponent,
        root.injective.eq_iff, eq_comm]
    rw [← he]
    split_ifs with hj
    · exact hValueZero.mpr hj
    · exact lt_of_le_of_ne b.property (fun hn => hj (hValueZero.mp hn.symm))
  refine ⟨hD', fun i => ?_, fun i j hj => ?_⟩
  · let p := L.nonAnchorAt hL.card_nonAnchor i
    have ht := hTest p (labelCol hL p)
    rw [ite_eq_left rfl] at ht
    exact ht
  · have ht := hTest (L.nonAnchorAt hL.card_nonAnchor i) j
    rw [ite_eq_right hj] at ht
    exact ht

end Counting.RankExample
