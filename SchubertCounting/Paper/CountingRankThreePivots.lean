module

public import SchubertCounting.Paper.CountingPivotFirstRows
public import SchubertCounting.Paper.CountingPivotTensorExchange

/-! # Pivot values in the manuscript's rank-three reversal -/

@[expose] public section

namespace Counting

open Matrix

/-- The reversal word for three rows is `[0, 1, 0]`. -/
theorem rankThreeReversalWord : pivotReversalWord 3 = [0, 1, 0] := by
  decide +kernel

/-- The step index of the first, second, or third exchange in rank three. -/
def rankThreeReversalStep (i : Fin 3) : Fin (pivotReversalWord 3).length :=
  ⟨i.val, by simpa only [rankThreeReversalWord, List.length_cons, List.length_nil] using i.isLt⟩

/-- The successive row orders in the example, in zero-based notation. -/
theorem rankThreeReversalOrders :
    ((pivotReversalOrder 3 0 : Fin 3 → Fin 3) = ![0, 1, 2]) ∧
    ((pivotReversalOrder 3 1 : Fin 3 → Fin 3) = ![1, 0, 2]) ∧
    ((pivotReversalOrder 3 2 : Fin 3 → Fin 3) = ![1, 2, 0]) ∧
    ((pivotReversalOrder 3 3 : Fin 3 → Fin 3) = ![2, 1, 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide +kernel

/-- Each pair is recorded in the original row labels. -/
theorem rankThreeReversalRows (i : Fin 3) :
    pivotReversalRows (rankThreeReversalStep i) = ![(0, 1), (0, 2), (1, 2)] i := by
  fin_cases i <;> decide +kernel

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

local notation "U" => (Matrix (Fin 3) (Fin 3) D)ˣ

private theorem rankThreePivot_step_pair (ν : AddValuation D (WithTop Γ)) (A : U) (i : Fin 3) :
    let d (s : ℕ) := divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A (pivotReversalOrder 3 s)
    let p := (![(0, 1), (0, 2), (1, 2)] : Fin 3 → Fin 3 × Fin 3) i
    (∀ j, j ≠ p.1 → j ≠ p.2 → d (i.val + 1) j = d i.val j) ∧
      d (i.val + 1) p.1 + d (i.val + 1) p.2 = d i.val p.1 + d i.val p.2 := by
  intro d p
  let k := rankThreeReversalStep i
  have hs := divisionRingOrderedPivotValues_step_pair ν (AddMonoidHom.id Γ) A
    (pivotReversalOrder 3 i.val) ((pivotReversalWord 3)[k.val])
  have hρ : pivotReversalOrder 3 (i.val + 1) =
      pivotReversalOrder 3 i.val * adjSwap (n := 3) ((pivotReversalWord 3)[k.val]) :=
    pivotReversalOrder_succ k
  dsimp only at hs
  rw [← hρ] at hs
  change (∀ j, j ≠ (pivotReversalRows k).1 → j ≠ (pivotReversalRows k).2 →
    d (i.val + 1) j = d i.val j) ∧
      d (i.val + 1) (pivotReversalRows k).1 + d (i.val + 1) (pivotReversalRows k).2 =
        d i.val (pivotReversalRows k).1 + d i.val (pivotReversalRows k).2 at hs
  rw [rankThreeReversalRows i] at hs
  exact hs

private theorem rankThreePivot_advances (ν : AddValuation D (WithTop Γ)) (A : U)
    (hD : ∀ i j, j ≤ i → A.val i j ≠ 0)
    (hM : val0 ν (A.val 1 0) + val0 ν (A.val 2 1) < val0 ν (A.val 1 1) + val0 ν (A.val 2 0)) :
    let d (s : ℕ) := divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A (pivotReversalOrder 3 s)
    d 1 1 = val0 ν (A.val 1 0) ∧ d 2 2 = val0 ν (A.val 2 1) ∧ d 3 2 = val0 ν (A.val 2 0) := by
  intro d
  let ρ₁ := pivotReversalOrder 3 1
  let ρ₂ := pivotReversalOrder 3 2
  let ρ₃ := pivotReversalOrder 3 3
  have h₁ : ρ₁ 0 = 1 := congrFun rankThreeReversalOrders.2.1 0
  have h₂ : ρ₂ 0 = 1 := congrFun rankThreeReversalOrders.2.2.1 0
  have h₂' : ρ₂ 1 = 2 := congrFun rankThreeReversalOrders.2.2.1 1
  have h₃ : ρ₃ 0 = 2 := congrFun rankThreeReversalOrders.2.2.2 0
  refine ⟨?_, ?_, ?_⟩
  · have h := divisionRingPivotValues_fst_of_ne_zero ν (AddMonoidHom.id Γ) A ρ₁
      (show A.val (ρ₁ 0) 0 ≠ 0 by rw [h₁]; exact hD _ _ (by decide))
    rw [h₁] at h
    exact h
  · let correction := (A.val 2 0 * (A.val 1 0)⁻¹) * A.val 1 1
    have h10 := hD 1 0 (by decide)
    have h20 := hD 2 0 (by decide)
    have h11 := hD 1 1 (by decide)
    have hc : correction ≠ 0 := mul_ne_zero (mul_ne_zero h20 (inv_ne_zero h10)) h11
    have hv : val0 ν correction = val0 ν (A.val 1 1) + val0 ν (A.val 2 0) - val0 ν (A.val 1 0) := by
      dsimp only [correction]
      rw [val0_mul ν (mul_ne_zero h20 (inv_ne_zero h10)) h11,
        val0_mul ν h20 (inv_ne_zero h10), val0_inv ν h10]
      abel
    have hLt : val0 ν (A.val 2 1) < val0 ν correction := by
      rw [hv, lt_sub_iff_add_lt, add_comm (val0 ν (A.val 2 1))]
      exact hM
    obtain ⟨hn, hVal⟩ := val0_sub_of_lt ν (hD 2 1 (by decide)) hc hLt
    have hh := divisionRingPivotValues_snd_of_ne_zero ν (AddMonoidHom.id Γ) A ρ₂
      (show A.val (ρ₂ 0) 0 ≠ 0 by rw [h₂]; exact h10)
      (show A.val (ρ₂ 1) 1 - (A.val (ρ₂ 1) 0 * (A.val (ρ₂ 0) 0)⁻¹) * A.val (ρ₂ 0) 1 ≠ 0 by
        rw [h₂, h₂']; exact hn)
    rw [h₂, h₂'] at hh
    exact hh.trans hVal
  · have h := divisionRingPivotValues_fst_of_ne_zero ν (AddMonoidHom.id Γ) A ρ₃
      (show A.val (ρ₃ 0) 0 ≠ 0 by rw [h₃]; exact hD _ _ (by decide))
    rw [h₃] at h
    exact h

/-- The rank-three table of Gaussian pivot valuations, indexed by the
original row labels, in each of the four row orders of the example. -/
theorem rankThreePivotReversal (ν : AddValuation D (WithTop Γ)) (A : U)
    (hT : ∀ i j, i < j → A.val i j = 0) (hD : ∀ i j, j ≤ i → A.val i j ≠ 0)
    (hM : val0 ν (A.val 1 0) + val0 ν (A.val 2 1) < val0 ν (A.val 1 1) + val0 ν (A.val 2 0)) :
    let d (s : ℕ) := divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A (pivotReversalOrder 3 s)
    let ω (i j : Fin 3) := val0 ν (A.val i j)
    d 0 = ![ω 0 0, ω 1 1, ω 2 2] ∧
    d 1 = ![ω 0 0 - ω 1 0 + ω 1 1, ω 1 0, ω 2 2] ∧
    d 2 = ![ω 0 0 - ω 1 0 + ω 1 1 + ω 2 2 - ω 2 1, ω 1 0, ω 2 1] ∧
    d 3 = ![ω 0 0 - ω 1 0 + ω 1 1 + ω 2 2 - ω 2 1, ω 1 0 + ω 2 1 - ω 2 0, ω 2 0] := by
  intro d ω
  obtain ⟨hA₁, hA₂, hA₃⟩ := rankThreePivot_advances ν A hD hM
  change d 1 1 = ω 1 0 at hA₁
  change d 2 2 = ω 2 1 at hA₂
  change d 3 2 = ω 2 0 at hA₃
  have h0 (i : Fin 3) : d 0 i = ω i i := by
    change divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A 1 i = _
    exact congrFun (divisionRingPivotValues_lower_diagonal ν (AddMonoidHom.id Γ) A hT
      (fun j => hD j j le_rfl)) i
  obtain ⟨hf₀, hs₀⟩ := rankThreePivot_step_pair ν A 0
  obtain ⟨hf₁, hs₁⟩ := rankThreePivot_step_pair ν A 1
  obtain ⟨hf₂, hs₂⟩ := rankThreePivot_step_pair ν A 2
  change ∀ j : Fin 3, j ≠ 0 → j ≠ 1 → d 1 j = d 0 j at hf₀
  change ∀ j : Fin 3, j ≠ 0 → j ≠ 2 → d 2 j = d 1 j at hf₁
  change ∀ j : Fin 3, j ≠ 1 → j ≠ 2 → d 3 j = d 2 j at hf₂
  change d 1 0 + d 1 1 = d 0 0 + d 0 1 at hs₀
  change d 2 0 + d 2 2 = d 1 0 + d 1 2 at hs₁
  change d 3 1 + d 3 2 = d 2 1 + d 2 2 at hs₂
  have h1L : d 1 0 = ω 0 0 - ω 1 0 + ω 1 1 := by
    rw [h0, h0, hA₁] at hs₀
    calc
      d 1 0 = ω 0 0 + ω 1 1 - ω 1 0 := by rw [← hs₀, add_sub_cancel_right]
      _ = _ := by abel
  have h1R : d 1 2 = ω 2 2 := (hf₀ 2 (by decide) (by decide)).trans (h0 2)
  have h2L : d 2 0 = ω 0 0 - ω 1 0 + ω 1 1 + ω 2 2 - ω 2 1 := by
    rw [hA₂, h1L, h1R] at hs₁
    rw [← hs₁, add_sub_cancel_right]
  have h2M : d 2 1 = ω 1 0 := (hf₁ 1 (by decide) (by decide)).trans hA₁
  have h3L : d 3 0 = ω 0 0 - ω 1 0 + ω 1 1 + ω 2 2 - ω 2 1 :=
    (hf₂ 0 (by decide) (by decide)).trans h2L
  have h3M : d 3 1 = ω 1 0 + ω 2 1 - ω 2 0 := by
    rw [hA₃, h2M, hA₂] at hs₂
    rw [← hs₂, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact h0 0
    · exact h0 1
    · exact h0 2
  · funext i
    fin_cases i
    · exact h1L
    · exact hA₁
    · exact h1R
  · funext i
    fin_cases i
    · exact h2L
    · exact h2M
    · exact hA₂
  · funext i
    fin_cases i
    · exact h3L
    · exact h3M
    · exact hA₃

end Counting
