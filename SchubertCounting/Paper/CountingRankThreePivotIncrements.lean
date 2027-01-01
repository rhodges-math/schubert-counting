module

public import SchubertCounting.Paper.CountingRankThreePivots

/-! # The increments of the rank-three pivot example -/

@[expose] public section

namespace Counting

open Matrix

variable {D Γ : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

local notation "U" => (Matrix (Fin 3) (Fin 3) D)ˣ

/-- The three pairs of exchange increments in the pivot example. -/
theorem rankThreePivotIncrements (ν : AddValuation D (WithTop Γ)) (A : U)
    (hT : ∀ i j, i < j → A.val i j = 0) (hD : ∀ i j, j ≤ i → A.val i j ≠ 0)
    (hM : val0 ν (A.val 1 0) + val0 ν (A.val 2 1) < val0 ν (A.val 1 1) + val0 ν (A.val 2 0)) :
    let f (i : Fin 3) :=
      divisionRingReversalIncrements ν (AddMonoidHom.id Γ) A (rankThreeReversalStep i)
    let ω (i j : Fin 3) := val0 ν (A.val i j)
    f 0 = (ω 1 0 - ω 0 0, ω 1 0 - ω 1 1) ∧
      f 1 = (ω 2 1 - (ω 0 0 - ω 1 0 + ω 1 1), ω 2 1 - ω 2 2) ∧
      f 2 = (ω 2 0 - ω 1 0, ω 2 0 - ω 2 1) := by
  intro f ω
  let d (s : ℕ) := divisionRingOrderedPivotValues ν (AddMonoidHom.id Γ) A (pivotReversalOrder 3 s)
  have hf (i : Fin 3) :
      let p := (![(0, 1), (0, 2), (1, 2)] : Fin 3 → Fin 3 × Fin 3) i
      f i = (d (i.val + 1) p.2 - d i.val p.1, d (i.val + 1) p.2 - d i.val p.2) := by
    intro p
    let q := pivotReversalRows (rankThreeReversalStep i)
    change (d (i.val + 1) q.2 - d i.val q.1, d (i.val + 1) q.2 - d i.val q.2) = _
    rw [show q = p from rankThreeReversalRows i]
  have h₀ : f 0 = (d 1 1 - d 0 0, d 1 1 - d 0 1) := hf 0
  have h₁ : f 1 = (d 2 2 - d 1 0, d 2 2 - d 1 2) := hf 1
  have h₂ : f 2 = (d 3 2 - d 2 1, d 3 2 - d 2 2) := hf 2
  obtain ⟨hD₀, hD₁, hD₂, hD₃⟩ := rankThreePivotReversal ν A hT hD hM
  have v₀ : d 0 = ![ω 0 0, ω 1 1, ω 2 2] := hD₀
  have v₁ : d 1 = ![ω 0 0 - ω 1 0 + ω 1 1, ω 1 0, ω 2 2] := hD₁
  have v₂ : d 2 = ![ω 0 0 - ω 1 0 + ω 1 1 + ω 2 2 - ω 2 1, ω 1 0, ω 2 1] := hD₂
  have v₃ : d 3 = ![ω 0 0 - ω 1 0 + ω 1 1 + ω 2 2 - ω 2 1, ω 1 0 + ω 2 1 - ω 2 0, ω 2 0] := hD₃
  rw [h₀, h₁, h₂, v₀, v₁, v₂, v₃]
  exact ⟨rfl, rfl, rfl⟩

/-- With the initial diagonal values, either column of the example's
increments recovers the remaining entries in the displayed order. -/
theorem rankThreePivotRecovery (ν : AddValuation D (WithTop Γ)) (A : U)
    (hT : ∀ i j, i < j → A.val i j = 0) (hD : ∀ i j, j ≤ i → A.val i j ≠ 0)
    (hM : val0 ν (A.val 1 0) + val0 ν (A.val 2 1) < val0 ν (A.val 1 1) + val0 ν (A.val 2 0)) :
    let f (i : Fin 3) :=
      divisionRingReversalIncrements ν (AddMonoidHom.id Γ) A (rankThreeReversalStep i)
    let ω (i j : Fin 3) := val0 ν (A.val i j)
    (ω 1 0 = ω 0 0 + (f 0).1 ∧
      ω 2 1 = ω 0 0 - ω 1 0 + ω 1 1 + (f 1).1 ∧
      ω 2 0 = ω 1 0 + (f 2).1) ∧
    (ω 1 0 = ω 1 1 + (f 0).2 ∧
      ω 2 1 = ω 2 2 + (f 1).2 ∧
      ω 2 0 = ω 2 1 + (f 2).2) := by
  intro f ω
  obtain ⟨h₀, h₁, h₂⟩ := rankThreePivotIncrements ν A hT hD hM
  change f 0 = (ω 1 0 - ω 0 0, ω 1 0 - ω 1 1) at h₀
  change f 1 = (ω 2 1 - (ω 0 0 - ω 1 0 + ω 1 1), ω 2 1 - ω 2 2) at h₁
  change f 2 = (ω 2 0 - ω 1 0, ω 2 0 - ω 2 1) at h₂
  rw [h₀, h₁, h₂]
  have recover (a b : Γ) : b = a + (b - a) := by rw [← add_sub_assoc, add_sub_cancel_left]
  exact ⟨⟨recover _ _, recover _ _, recover _ _⟩, recover _ _, recover _ _, recover _ _⟩

end Counting
