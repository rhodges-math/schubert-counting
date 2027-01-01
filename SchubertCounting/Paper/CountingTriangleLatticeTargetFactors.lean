module

public import SchubertCounting.Paper.CountingTriangleLatticeTargetPivotValues
public import SchubertCounting.Paper.CountingTriangleLatticeIntegralFactors
public import SchubertCounting.Paper.CountingFullDifferentialPivotCoordinates
public import SchubertCounting.Paper.CountingValueLatticeBackstepMonge

/-! # The displayed target tensor factors are integral bases -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
local notation "revWord" => insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
local notation "FactorIndex" => Fin (m + 1 + List.length revWord)

private theorem orderedPivotStepCost_eq_increments (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (ρ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    let a := orderedPivotValues ν ψ A ρ
    let b := orderedPivotValues ν ψ A (ρ * adjSwap (n := m + 1) i)
    let l := ρ (letterLeft (n := m + 1) i)
    let r := ρ (letterRight (n := m + 1) i)
    pivotStepCost a b = (b r - a l) ⊗ₜ[ℚ] (b r - a r) := by
  intro a b l r
  let B := (permMatrixUnit K (m + 1) ρ)⁻¹ * A
  let L := letterLeft (n := m + 1) i
  let R := letterRight (n := m + 1) i
  let s := adjSwap (n := m + 1) i
  let S := permMatrixUnit K (m + 1) s
  obtain ⟨F⟩ := exists_lowerBruhatForm B
  have ha (j) : a (ρ j) = F.pivotValues ν ψ j := by
    change matrixPivotValues ν ψ B (ρ.symm (ρ j)) = _
    rw [Equiv.symm_apply_apply, matrixPivotValues_eq ν ψ F]
  have hb (j) : b (ρ j) = matrixPivotValues ν ψ (S * B) (s j) := by
    change orderedPivotValues ν ψ A (ρ * s) (ρ j) = _
    rw [orderedPivotValues_mul_adjSwap]
    change matrixPivotValues ν ψ (S * B) (s (ρ.symm (ρ j))) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨hFix, hPair⟩ := F.row_exchange_pivots ν ψ i
  have hfixed (j) (hjl : j ≠ l) (hjr : j ≠ r) : b j = a j := by
    obtain ⟨j, rfl⟩ := ρ.surjective j
    rw [ha, hb]
    exact hFix j (fun he => hjl (congrArg ρ he)) (fun he => hjr (congrArg ρ he))
  have htotal : b l + b r = a l + a r := by
    change b (ρ L) + b (ρ R) = a (ρ L) + a (ρ R)
    simp only [ha, hb]
    have hsum := congrArg (fun z : V × V => z.1 + z.2) hPair
    by_cases hlt : F.perm.symm L < F.perm.symm R
    · rw [ite_eq_left hlt] at hsum
      refine hsum.trans ?_
      by_cases hz : F.lower.val (letterRight (n := m + 1) i) (letterLeft (n := m + 1) i) = 0
      · simp [valuedPivotReflect, hz, L, R]
      · simp only [valuedPivotReflect, ite_eq_right hz, pivotReflect]
        abel
    · rwa [ite_eq_right hlt] at hsum
  have hbl : b l = a l + a r - b r := by rw [← htotal, add_sub_cancel_right]
  let E : PivotExchange a b (b r - a l) (b r - a r) :=
    ⟨l, r, ρ.injective.ne (letterLeft_ne_letterRight (n := m + 1) i),
      by rw [hbl]; abel, by abel, by rw [hbl]; abel, by abel, hfixed⟩
  exact E.stepCost

/-- The two lists in the diagonal and exchange-pivot presentation of the target tensor. -/
noncomputable def targetTensorFactorLists (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    (FactorIndex → V) × (FactorIndex → V) :=
  let word := revWord
  let ρ (j : ℕ) := wordPerm (word.take j)
  let p (j : ℕ) := orderedPivotValues ν ψ A (ρ j)
  let δ (i : Fin (m + 1)) := ψ (val0 ν (A.val i i))
  let L (i : Fin word.length) := ρ i.val (letterLeft (n := m + 1) word[i.val])
  let R (i : Fin word.length) := ρ i.val (letterRight (n := m + 1) word[i.val])
  ⟨Fin.append δ (fun i => p (i.val + 1) (R i) - p i.val (L i)),
    Fin.append δ (fun i => p (i.val + 1) (R i) - p i.val (R i))⟩

/-- The displayed factors pair to the intrinsic target tensor. -/
theorem targetTensorFactorLists_tensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    let F := targetTensorFactorLists ν ψ A
    matrixExchangeTensor ν ψ A + rowDiagTensor ν ψ A.val A.val = ∑ i, F.1 i ⊗ₜ[ℚ] F.2 i := by
  intro F
  let word := revWord
  let ρ (j : ℕ) := wordPerm (word.take j)
  let p (j : ℕ) := orderedPivotValues ν ψ A (ρ j)
  let δ (i : Fin (m + 1)) := ψ (val0 ν (A.val i i))
  let L (i : Fin word.length) := ρ i.val (letterLeft (n := m + 1) word[i.val])
  let R (i : Fin word.length) := ρ i.val (letterRight (n := m + 1) word[i.val])
  let x (i : Fin word.length) := p (i.val + 1) (R i) - p i.val (L i)
  let y (i : Fin word.length) := p (i.val + 1) (R i) - p i.val (R i)
  change _ = ∑ i, Fin.append δ x i ⊗ₜ[ℚ] Fin.append δ y i
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [add_comm (matrixExchangeTensor ν ψ A)]
  congr 1
  change (∑ j ∈ Finset.range word.length, pivotStepCost (p j) (p (j + 1))) =
    ∑ i, x i ⊗ₜ[ℚ] y i
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hStep : ρ (i.val + 1) = ρ i.val * adjSwap (n := m + 1) word[i.val] := by
    change wordPerm (word.take (i.val + 1)) = wordPerm (word.take i.val) * _
    rw [List.take_succ_eq_append_getElem i.isLt, wordPerm_append, wordPerm_singleton]
  change pivotStepCost (p i.val) (p (i.val + 1)) =
    (p (i.val + 1) (R i) - p i.val (L i)) ⊗ₜ[ℚ] (p (i.val + 1) (R i) - p i.val (R i))
  simpa only [p, hStep, L, R] using orderedPivotStepCost_eq_increments ν ψ A (ρ i.val) word[i.val]

/-- The two target tensor factor lists are integral bases of
the lattice of lower entry values. The flags are opposite and the tensor has rank N. -/
theorem monge_target_tensor_factor_bases (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (hT : IsMongeTarget ν A.val)
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (A.val e.row e.col)))) :
    let S := AddSubgroup.closure
      (Set.range (fun e : LowerPos (m + 1) => ψ (val0 ν (A.val e.row e.col))))
    let F := targetTensorFactorLists ν ψ A
    let Θ := matrixExchangeTensor ν ψ A + rowDiagTensor ν ψ A.val A.val
    InUpperOrbit Fin.revPerm A.val ∧ tensorRank Θ = numLower (m + 1) ∧
      LinearIndependent ℤ F.1 ∧ LinearIndependent ℤ F.2 ∧
      AddSubgroup.closure (Set.range F.1) = S ∧ AddSubgroup.closure (Set.range F.2) = S := by
  intro S F Θ
  have hm := strictMongeValue_of_isMongeTarget ν hT
  obtain ⟨hOpp, hRank⟩ := monge_target_exchange_tensor_rank ν ψ A hT.zero hT.ne_zero hm hi
  obtain ⟨B, C, hB, hC, hTensor⟩ := exists_mongeTarget_integral ν ψ hT.zero hT.ne_zero hm hi
  have hEq : B.target = A := Units.ext B.target_eq
  have hMatrix : Θ = rowTensorMatrix B.basisValues.get (fun i j => (C i j : ℚ)) := by
    rw [B.tensor_eq_exchangeTensor ν ψ, hEq] at hTensor
    exact hTensor
  have hLen : Fintype.card (Fin B.basisValues.length) = numLower (m + 1) := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.span B.valuesIndependent), ← B.values_span]
    exact Module.finrank_eq_card_basis (Module.Basis.span hi)
  let e : Fin B.basisValues.length ≃ FactorIndex :=
    Fintype.equivOfCardEq (hLen.trans (Fintype.card_congr (targetReversalEquiv (m + 1))).symm)
  let x := F.1 ∘ e
  let y := F.2 ∘ e
  have hL (i : FactorIndex) : F.1 i ∈ S := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · dsimp only [F, targetTensorFactorLists]
      rw [Fin.append_left]
      exact AddSubgroup.subset_closure ⟨LowerPos.mk j j le_rfl, rfl⟩
    · dsimp only [F, targetTensorFactorLists]
      rw [Fin.append_right]
      exact S.sub_mem (monge_orderedPivotValues_mem_target ν ψ A hT _ _)
        (monge_orderedPivotValues_mem_target ν ψ A hT _ _)
  have hR (i : FactorIndex) : F.2 i ∈ S := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · dsimp only [F, targetTensorFactorLists]
      rw [Fin.append_left]
      exact AddSubgroup.subset_closure ⟨LowerPos.mk j j le_rfl, rfl⟩
    · dsimp only [F, targetTensorFactorLists]
      rw [Fin.append_right]
      exact S.sub_mem (monge_orderedPivotValues_mem_target ν ψ A hT _ _)
        (monge_orderedPivotValues_mem_target ν ψ A hT _ _)
  have hX (i) : x i ∈ AddSubgroup.closure (Set.range B.basisValues.get) := hB.symm ▸ hL (e i)
  have hY (i) : y i ∈ AddSubgroup.closure (Set.range B.basisValues.get) := hB.symm ▸ hR (e i)
  have hPair : (∑ i, x i ⊗ₜ[ℚ] y i) = Θ :=
    (e.sum_comp fun i => F.1 i ⊗ₜ[ℚ] F.2 i).trans (targetTensorFactorLists_tensor ν ψ A).symm
  obtain ⟨hXi, hYi, hXs, hYs⟩ := integral_factor_bases_of_unimodular B.basisValues.get
    x y B.valuesIndependent hX hY C (by rw [hC]; exact isUnit_one) (hMatrix.symm.trans hPair.symm)
  have hFi : LinearIndependent ℚ F.1 := by
    simpa [x, Function.comp_assoc] using hXi.comp e.symm e.symm.injective
  have hGi : LinearIndependent ℚ F.2 := by
    simpa [y, Function.comp_assoc] using hYi.comp e.symm e.symm.injective
  have hXs' : Set.range x = Set.range F.1 := e.surjective.range_comp _
  have hYs' : Set.range y = Set.range F.2 := e.surjective.range_comp _
  rw [hXs', hB] at hXs
  rw [hYs', hB] at hYs
  exact ⟨hOpp, hRank, (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hFi,
    (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hGi, hXs, hYs⟩

end Counting
