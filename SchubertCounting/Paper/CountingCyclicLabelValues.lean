module

public import SchubertCounting.Paper.CountingCyclicSharedCoordinates
public import SchubertCounting.Paper.CountingCyclicChartPairs

/-! # Rotated parameter values depend only on the original label -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "ar" => a'
local notation "br" => (Fin.revPerm * z)
local notation "zr" => (Fin.revPerm * a)
local notation "ℓ" => numParams a a' z
local notation "ℓr" => numParams ar br zr
local notation "K" => IterPuiseux b

/-- Two solutions carrying the same label have identical parameter values after
rotation, whenever the rotated representatives are expressed in their charts. -/
theorem rotatedChart_values_eq_of_label
    {ω : LowerPos n → Fin b → ℚ} {L : Label n ℓ}
    (hL : L.IsLabel z) (hC : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω)
    (hd : Fintype.card (AllowedPos z) + ℓ = numLower n)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hra : (permutationCoxeterSystem n).BruhatLE zr ar)
    (hrb : (permutationCoxeterSystem n).BruhatLE zr br)
    {g U τ V g' U' τ' V' : Matrix (Fin n) (Fin n) K}
    {q q' : Fin ℓ → K} {r r' : Fin ℓr → K}
    (hg : IsValuedTarget ω g) (hg' : IsValuedTarget ω g')
    (hq : ChartSolution a a' z g q) (hq' : ChartSolution a a' z g' q')
    (hW : ∀ i, valVec b (q i) = L.values ω i)
    (hW' : ∀ i, valVec b (q' i) = L.values ω i)
    (hFac : IsFactor g U τ V) (hFac' : IsFactor g' U' τ' V')
    (hr : ∀ i, r i ≠ 0) (hr' : ∀ i, r' i ≠ 0)
    (hRep :
        SameFlagPair (chartFlagPair ar br zr r) (rotatedFlagPair g U (chartFlagPair a a' z q).1))
    (hRep' : SameFlagPair (chartFlagPair ar br zr r')
        (rotatedFlagPair g' U' (chartFlagPair a a' z q').1)) :
    ∀ i, valVec b (r i) = valVec b (r' i) := by
  obtain ⟨f, f', A, B, hA, hB, hA', hB', hValue⟩ :=
    exists_common_rational_rotatedFlags hL hC hω hd ha ha' hg hg' hq hq' hW hW' hFac hFac'
  obtain ⟨⟨C, hC₁, hEq₁⟩, ⟨E, hE, hEq₂⟩⟩ := hRep
  obtain ⟨⟨C', hC₁', hEq₁'⟩, ⟨E', hE', hEq₂'⟩⟩ := hRep'
  let dx := paramCount ar zr
  have hRow (j : Fin dx) : valVec b (xPart dx r j) = valVec b (xPart dx r' j) := by
    have h := readPar_of_field_map f.toRingHom hra (isUnit_xPart hr) hC₁ (hA.trans hEq₁) j
    have h' := readPar_of_field_map f'.toRingHom hra (isUnit_xPart hr') hC₁' (hA'.trans hEq₁') j
    rw [← h, ← h']
    exact hValue _
  have hCol (j : Fin (paramCount br zr)) : valVec b (yPart dx r j) = valVec b (yPart dx r' j) := by
    have h := readPar_of_field_map f.toRingHom hrb (isUnit_yPart hr) hE (hB.trans hEq₂) j
    have h' := readPar_of_field_map f'.toRingHom hrb (isUnit_yPart hr') hE' (hB'.trans hEq₂') j
    rw [← h, ← h']
    exact hValue _
  intro i
  by_cases hi : i.val < dx
  · simpa [xPart, i.isLt, hi] using hRow ⟨i.val, hi⟩
  · have hlt : i.val - dx < paramCount br zr := by
      have := i.isLt
      unfold numParams at this
      omega
    have hIdx : dx + (i.val - dx) = i.val := Nat.add_sub_of_le (not_lt.mp hi)
    simpa only [yPart, Fin.val_mk, hIdx, i.isLt, ↓reduceDIte] using hCol ⟨i.val - dx, hlt⟩

end Counting
