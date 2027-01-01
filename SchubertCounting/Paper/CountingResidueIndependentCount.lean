module

public import SchubertCounting.Paper.CountingResidueRecoverLabel
public import SchubertCounting.Paper.CountingResidueLabelCardinality
public import SchubertCounting.Paper.CountingSpanChartValueSpan
public import SchubertCounting.Paper.CountingGenericThirdChart
public import SchubertCounting.SchubertIntersections.Coefficient

/-! # The label sum counts the independent solutions -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA SchubertIntersections

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
local notation "σ" => Fin (numParams a a' z)
local notation "Lab" => Label n (numParams a a' z)

open Classical in
/-- The finite collection of labels consistent for an independent valued target.
A scaling tuple realizes the values specified by the integer exponent rows. -/
noncomputable def valuationConsistentLabels (ν : AddValuation K (WithTop Γ))
    (T : Matrix (Fin n) (Fin n) K) : Finset Lab :=
  (labelCandidates n (numParams a a' z) (Fintype.card (AllowedPos z))).filter fun L =>
    ∃ hL : L.IsLabel z, ∃ r : σ → K, (∀ i, r i ≠ 0) ∧
      LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col)) (fun i => val0 ν (r i)) ∧
      LabelConsistentAt (k := k) ν L hL T r

/-- Membership in the valuation-consistent labels, unfolded. -/
theorem mem_valuationConsistentLabels (ν : AddValuation K (WithTop Γ))
    (T : Matrix (Fin n) (Fin n) K) (L : Lab) :
    L ∈ valuationConsistentLabels (a := a) (a' := a') (z := z) (k := k) ν T ↔
      ∃ hL : L.IsLabel z, ∃ r : σ → K, (∀ i, r i ≠ 0) ∧
        LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
          (fun i => val0 ν (r i)) ∧
        LabelConsistentAt (k := k) ν L hL T r := by
  classical
  rw [valuationConsistentLabels, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_labelCandidates h.choose.row_bound, h⟩⟩

variable [Module ℚ Γ] [IsAlgClosed k] [IsAlgClosed K]

/-- In every characteristic, the label sum is the number of solutions whose
parameter values are rationally independent. -/
theorem card_independent_solutions_eq_weights
    (ν : AddValuation K (WithTop Γ))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    let Q := {q : σ → K // ChartSolution a a' z T q ∧ LinearIndependent ℚ (fun i => val0 ν (q i))}
    Finite Q ∧ Nat.card Q =
      ∑ L ∈ valuationConsistentLabels (a := a) (a' := a') (z := z) (k := k) ν T, L.weight := by
  classical
  let ω (e : LowerPos n) := val0 ν (T e.row e.col)
  let J := ↥(valuationConsistentLabels (a := a) (a' := a') (z := z) (k := k) ν T)
  let Q := {q : σ → K // ChartSolution a a' z T q ∧ LinearIndependent ℚ (fun i => val0 ν (q i))}
  have hMem (j : J) : ∃ hL : (j.val : Lab).IsLabel z, ∃ r : σ → K, (∀ i, r i ≠ 0) ∧
      LabelCarriesValues j.val ω (fun i => val0 ν (r i)) ∧
      LabelConsistentAt (k := k) ν j.val hL T r :=
    (mem_valuationConsistentLabels ν T j.val).mp j.property
  choose hL r hr hCarry hCons using hMem
  let F (j : J) := LabelValueFiber (a := a) (a' := a') (z := z) ν.toValuation T (r j)
  have hVal {q : σ → K} (hq : ∀ i, q i ≠ 0) {j : J} (h : ∀ i, ν (q i) = ν (r j i)) :
      (fun i => val0 ν (q i)) = fun i => val0 ν (r j i) := by
    funext i
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν (hq i), coe_val0 ν (hr j i)]
    exact h i
  have hRecover (q : Q) : ∃! j : J, ∀ i, ν (q.val i) = ν (r j i) := by
    obtain ⟨L, ⟨hLq, hc, hConsq⟩, -⟩ :=
      (chartSolution_recovers_iff_independent ν hz hz' hdim T hT hTn hω
        q.val q.property.1 hConst).mpr q.property.2
    let j : J := ⟨L, (mem_valuationConsistentLabels ν T L).mpr
      ⟨hLq, q.val, q.property.1.1, hc, hConsq⟩⟩
    refine ⟨j, ?_, ?_⟩
    · have hv := label_values_eq_of_carries hLq ω _ _ hc (hCarry j)
      intro i
      rw [← coe_val0 ν (q.property.1.1 i), ← coe_val0 ν (hr j i), congrFun hv i]
    · intro j' h
      apply Subtype.ext
      have hc' : LabelCarriesValues j'.val ω (fun i => val0 ν (q.val i)) := by
        rw [hVal q.property.1.1 h]
        exact hCarry j'
      exact label_eq_of_carries_same_values (hL j') hLq ω _ hω hc' hc
  have hInd (j : J) (q : F j) : LinearIndependent ℚ (fun i => val0 ν (q.val i)) := by
    rw [hVal q.property.1.1 q.property.2]
    exact (Label.anchorParamValues_independent (hL j) ω _ hω (hCarry j)).comp Sum.inr
      Sum.inr_injective
  let lab (q : Q) : J := (hRecover q).exists.choose
  have hLab (q : Q) (j : J) : lab q = j ↔ ∀ i, ν (q.val i) = ν (r j i) := by
    have h := (hRecover q).exists.choose_spec
    refine ⟨fun e => e ▸ h, fun he => ?_⟩
    obtain ⟨j₀, -, hj₀⟩ := hRecover q
    exact (hj₀ (lab q) h).trans (hj₀ j he).symm
  let E : Q ≃ Σ j, F j := (Equiv.sigmaFiberEquiv lab).symm.trans
    (Equiv.sigmaCongrRight fun j =>
      ⟨fun q => ⟨q.val.val, q.val.property.1, (hLab q.val j).mp q.property⟩,
       fun q => ⟨⟨q.val, q.property.1, hInd j q⟩, (hLab _ j).mpr q.property.2⟩,
       fun _ => rfl, fun _ => rfl⟩)
  have hCard (j : J) : Nat.card (F j) = j.val.weight :=
    card_label_fiber_of_consistent_at ν j.val (hL j) hz hz' hdim hdimThird
      T hT hTn hω (r j) (hr j) hConst (hCarry j) (hCons j)
  let _ (j : J) : Finite (F j) :=
    Nat.finite_of_card_ne_zero ((hCard j).trans_ne (Int.natAbs_ne_zero.mpr (hL j).det_ne))
  refine ⟨Finite.of_equiv (Σ j, F j) E.symm, ?_⟩
  rw [Nat.card_congr E, Nat.card_sigma]
  exact (Finset.sum_congr rfl fun j _ => hCard j).trans (Finset.sum_coe_sort _ _)

/-- A strictly Monge target has independent parameter values at every solution.
Thus its full chart cardinality is the label sum in every characteristic. -/
theorem card_chartSolutions_eq_weights_of_monge
    (ν : AddValuation K (WithTop Γ)) (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    let a := Fin.revPerm * u
    let a' := Fin.revPerm * v
    let z := Fin.revPerm * w
    let Q := {q // ChartSolution a a' z T q}
    Finite Q ∧ Nat.card Q =
      ∑ L ∈ valuationConsistentLabels (a := a) (a' := a') (z := z) (k := k) ν T, L.weight := by
  have hz := bruhatLE_rev_mul_iff.mpr hu
  have hz' := bruhatLE_rev_mul_iff.mpr hv
  have hn (i j : Fin n) (h : j ≤ i) : T i j ≠ 0 := hTn (LowerPos.mk i j h)
  have hInd q (hq : ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T q) :
      LinearIndependent ℚ (fun i => val0 ν (q i)) :=
    (chartSolution_valueSpan ν (AddMonoidHom.id Γ) hbal hz hz' hT hn hm hω hq).1
  have hIff (q : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)) → K) :
      ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T q ↔
        ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T q ∧
          LinearIndependent ℚ (fun i => val0 ν (q i)) :=
    ⟨fun h => ⟨h, hInd q h⟩, And.left⟩
  let E := Equiv.subtypeEquivRight hIff
  have h := card_independent_solutions_eq_weights ν hz hz'
    (card_allowedPos_add_numParams u v w hbal hz hz')
    (card_allowedPos_add_numParams_third u v w hbal hv)
    T hT hTn hω hConst
  exact ⟨@Finite.of_equiv _ _ h.1 E.symm, (Nat.card_congr E).trans h.2⟩

/-- The geometric generic count identifies the strictly Monge label sum with the
Schubert coefficient. -/
theorem schubertCoefficient_eq_weights_of_monge
    (ν : AddValuation K (WithTop Γ)) (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hGeometricCount : PairCount (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T
      (schubertCoefficient u v w)) :
    schubertCoefficient u v w = ∑ L ∈ valuationConsistentLabels (a := Fin.revPerm * u)
      (a' := Fin.revPerm * v) (z := Fin.revPerm * w) (k := k) ν T, L.weight :=
  (card_chartSolution (bruhatLE_rev_mul_iff.mpr hu)
    (bruhatLE_rev_mul_iff.mpr hv) hGeometricCount).symm.trans
    (card_chartSolutions_eq_weights_of_monge ν u v w hbal hu hv T hT hTn hω hm hConst).2

end Counting