module

public import SchubertCounting.Paper.CountingMinorCancellationGraph

/-! # The four output values in the cancelled minor example -/

@[expose] public section

namespace Counting

variable {K : Type*} [Field K] {b : ℕ}

local notation "G" => Lex (Fin b → ℚ)

/-- At the four orders specified by the exponent rows, the solved anchor
graph has the prescribed target values on all lower positions. -/
theorem ex2_anchoredOutput_values (ν : AddValuation K (WithTop G)) (g : LowerPos 4 → K)
    (ω : LowerPos 4 → Fin b → ℚ) (hM : IsStrictMonge ω)
    (hg : ∀ e, g e ≠ 0) (hω : ∀ e, val0 ν (g e) = toLex (ω e))
    (x y₁ y₂ y₃ : K) (hx : x ≠ 0) (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0)
    (hV : ∀ i : Fin 4, val0 ν (![x, y₁, y₂, y₃] i) = toLex (ex2CancellationValues ω i)) :
    ∀ e, ν (ex2AnchoredOutput g x y₁ y₂ y₃ e) = ν (g e) := by
  let W := ex2CancellationValues ω
  have hVx : val0 ν x = toLex (W 0) := hV 0
  have hV₁ : val0 ν y₁ = toLex (W 1) := hV 1
  have hV₂ : val0 ν y₂ = toLex (W 2) := hV 2
  have hV₃ : val0 ν y₃ = toLex (W 3) := hV 3
  obtain ⟨hL₁, hL₂, hL₃⟩ := ex2_cancellation_monge_orders hM
  have hPlus : y₁ + y₃ ≠ 0 ∧ val0 ν (y₁ + y₃) = toLex (W 1) := by
    have hLt : val0 ν y₁ < val0 ν (-y₃) := by rw [val0_neg, hV₁, hV₃]; exact hL₁
    simpa only [sub_neg_eq_add, hV₁] using val0_sub_of_lt ν h₁ (neg_ne_zero.mpr h₃) hLt
  have hMatch {u : K} (e : LowerPos 4) (hu : u ≠ 0) (hv : val0 ν u = toLex (ω e)) :
      ν u = ν (g e) := by
    rw [← coe_val0 ν hu, hv, ← hω e, coe_val0 ν (hg e)]
  intro e
  by_cases h21 : e = ex2Pos21
  · subst e
    let u := x * g ex2Pos11
    let v := (y₁ + y₃) * g ex2Pos22
    have hu : u ≠ 0 := mul_ne_zero hx (hg _)
    have hv : v ≠ 0 := mul_ne_zero hPlus.1 (hg _)
    have hU : val0 ν u = toLex (ω ex2Pos21) := by
      dsimp only [u]
      rw [val0_mul ν hx (hg _), hVx, hω]
      change toLex (ω ex2Pos21) - toLex (ω ex2Pos11) + toLex (ω ex2Pos11) = _
      rw [sub_add_cancel]
    have hV' : val0 ν v = toLex (W 1 + ω ex2Pos22) := by
      dsimp only [v]
      rw [val0_mul ν hPlus.1 (hg _), hPlus.2, hω]
      rfl
    have hLt : val0 ν u < val0 ν v := by rw [hU, hV']; exact hL₂
    obtain ⟨hn, he⟩ := val0_sub_of_lt ν hu hv hLt
    exact hMatch ex2Pos21 hn (he.trans hU)
  by_cases h32 : e = ex2Pos32
  · subst e
    have hN := neg_ne_zero.mpr (hg ex2Pos31)
    apply hMatch ex2Pos32 (div_ne_zero hN h₁)
    rw [val0_div_eq ν hN h₁, val0_neg, hω, hV₁]
    change toLex (ω ex2Pos31) - (toLex (ω ex2Pos31) - toLex (ω ex2Pos32)) = _
    rw [sub_sub_cancel]
  by_cases h33 : e = ex2Pos33
  · subst e
    have hP : y₁ * y₂ ≠ 0 := mul_ne_zero h₁ h₂
    apply hMatch ex2Pos33 (div_ne_zero (hg ex2Pos31) hP)
    rw [val0_div_eq ν (hg _) hP, val0_mul ν h₁ h₂, hω, hV₁, hV₂]
    change toLex (ω ex2Pos31) - ((toLex (ω ex2Pos31) - toLex (ω ex2Pos32)) +
      (toLex (ω ex2Pos32) - toLex (ω ex2Pos33))) = _
    abel
  by_cases h43 : e = ex2Pos43
  · subst e
    let u := (y₁ + y₃) * g ex2Pos42
    let v := g ex2Pos41
    have hu : u ≠ 0 := mul_ne_zero hPlus.1 (hg _)
    have hU : val0 ν u = toLex (W 1 + ω ex2Pos42) := by
      dsimp only [u]
      rw [val0_mul ν hPlus.1 (hg _), hPlus.2, hω]
      rfl
    have hLt : val0 ν u < val0 ν (-v) :=
        by rw [hU, val0_neg, show v = g ex2Pos41 from rfl, hω]; exact hL₃
    have hAdd : v + u ≠ 0 ∧ val0 ν (v + u) = toLex (W 1 + ω ex2Pos42) := by
      have hv : v ≠ 0 := hg ex2Pos41
      have h := val0_sub_of_lt ν hu (neg_ne_zero.mpr hv) hLt
      rw [sub_neg_eq_add, add_comm u v, hU] at h
      exact h
    have hP := mul_ne_zero h₂ h₃
    have hn : -(v + u) ≠ 0 := neg_ne_zero.mpr hAdd.1
    apply hMatch ex2Pos43 (div_ne_zero hn hP)
    change val0 ν (-(v + u) / (y₂ * y₃)) = _
    rw [val0_div_eq ν hn hP, val0_neg, hAdd.2, val0_mul ν h₂ h₃, hV₂, hV₃]
    change ((toLex (ω ex2Pos31) - toLex (ω ex2Pos32)) + toLex (ω ex2Pos42)) -
      ((toLex (ω ex2Pos32) - toLex (ω ex2Pos33)) +
        ((toLex (ω ex2Pos31) - toLex (ω ex2Pos32)) - (toLex (ω ex2Pos32) - toLex (ω ex2Pos33)) +
          toLex (ω ex2Pos42) - toLex (ω ex2Pos43))) = _
    abel
  simp [ex2AnchoredOutput, h21, h32, h33, h43]

end Counting
