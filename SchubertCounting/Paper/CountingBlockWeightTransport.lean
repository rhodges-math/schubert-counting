module

public import SchubertCounting.Paper.CountingAdmissible
public import SchubertCounting.Paper.CountingWeights

/-! # Transport of labels under an order-preserving extension of weights -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {n d b c : ℕ}
  (F : (Fin b → ℚ) →ₗ[ℚ] (Fin c → ℚ))

variable (hF : StrictMono fun v : Lex (Fin b → ℚ) => toLex (F (ofLex v)))

include hF in
/-- An order-preserving linear map of the weights preserves the strict Monge inequalities. -/
theorem isStrictMonge_map_weights {ω : LowerPos n → Fin b → ℚ} (hm : IsStrictMonge ω) :
    IsStrictMonge (F ∘ ω) := by
  intro i j k l hjl hli hik
  have hh := hF (hm i j k l hjl hli hik)
  simp only [ofLex_toLex, map_add] at hh
  exact hh

/-- The values of a label commute with a linear map of the weights. -/
theorem Label.values_map_weights (L : Label n d) (ω : LowerPos n → Fin b → ℚ) (i : Fin d) :
    L.values (F ∘ ω) i = F (L.values ω i) := by
  classical
  by_cases h : Fintype.card L.NonAnchor = d
  · simp only [Label.values, h, dite_eq_left, Label.anchorDiff, Function.comp_apply,
      map_sum, map_smul, map_sub]
  · simp only [Label.values, dite_eq_right h, Pi.zero_apply, map_zero]

private theorem expVal_map_weights (W : Fin d → Fin b → ℚ) (α : Fin d →₀ ℕ) :
    expVal (F ∘ W) α = F (expVal W α) := by
  simp only [expVal, Function.comp_apply, map_sum, map_smul]

include hF in
private theorem polyVec_map_weights (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) :
    polyVec (F ∘ W) f = F (polyVec W f) := by
  by_cases hf : f = 0
  · simp [hf, polyVec]
  · obtain ⟨α, ha, hva⟩ := exists_polyVec W hf
    obtain ⟨β, hb, hvb⟩ := exists_polyVec (F ∘ W) hf
    change toLex (polyVec (F ∘ W) f) = toLex (F (polyVec W f))
    apply le_antisymm
    · calc
        toLex (polyVec (F ∘ W) f) ≤ toLex (expVal (F ∘ W) α) := polyVec_le _ ha
        _ = toLex (F (polyVec W f)) := by rw [expVal_map_weights, hva]
    · rw [← hvb, expVal_map_weights]
      exact hF.monotone (polyVec_le W hb)

include hF in
private theorem hatVal_map_weights_tests {a a' z : Equiv.Perm (Fin n)}
    (ω : LowerPos n → Fin b → ℚ) {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
    (e : LowerPos n) (f : AllowedPos z) :
    (hatVal a a' z (F ∘ ω) L e f = 0 ↔ hatVal a a' z ω L e f = 0) ∧
      (0 < hatVal a a' z (F ∘ ω) L e f ↔ 0 < hatVal a a' z ω L e f) := by
  classical
  by_cases hN : cramerNum a a' z L e f = 0
  · rw [hatVal, hatVal, ite_eq_left hN, ite_eq_left hN]
    simp
  · let W := L.values ω
    let N := cramerNum a a' z L e f
    let D := anchorDet a a' z L
    let v := polyVec W N - polyVec W D + ω (anchorRows z L f) - ω e
    have hw : L.values (F ∘ ω) = F ∘ W := funext (L.values_map_weights F ω)
    have he : hatVal a a' z (F ∘ ω) L e f =
        ((toLex (F v) : Lex (Fin c → ℚ)) : WithTop (Lex (Fin c → ℚ))) := by
      rw [hatVal, ite_eq_right hN, hw, monoVal_eq hL]
      change ((toLex (polyVec (F ∘ W) N - polyVec (F ∘ W) D +
        F (ω (anchorRows z L f)) - F (ω e)) : Lex (Fin c → ℚ)) : WithTop (Lex (Fin c → ℚ))) = _
      simp only [v, polyVec_map_weights F hF, map_sub, map_add]
    have he₀ : hatVal a a' z ω L e f =
        ((toLex v : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) := by
      rw [hatVal, ite_eq_right hN, monoVal_eq hL]
    rw [he, he₀]
    let φ (u : Lex (Fin b → ℚ)) := toLex (F (ofLex u))
    have hZero : φ 0 = 0 := by
      change toLex (F 0) = toLex 0
      rw [map_zero]
    constructor
    · change ((φ (toLex v) : Lex (Fin c → ℚ)) : WithTop (Lex (Fin c → ℚ))) =
          ((0 : Lex (Fin c → ℚ)) : WithTop (Lex (Fin c → ℚ))) ↔
        ((toLex v : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) =
          ((0 : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ)))
      rw [WithTop.coe_inj, WithTop.coe_inj, ← hZero]
      refine ⟨fun h => ?_, congrArg φ⟩
      exact hF.injective (a₁ := toLex v) (a₂ := 0) h
    · change ((0 : Lex (Fin c → ℚ)) : WithTop (Lex (Fin c → ℚ))) <
          ((φ (toLex v) : Lex (Fin c → ℚ)) : WithTop (Lex (Fin c → ℚ))) ↔
        ((0 : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) <
          ((toLex v : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ)))
      rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe, ← hZero]
      exact hF.lt_iff_lt

include hF in
/-- Zero extension along a lexically ordered inclusion preserves the full
consistency test on each component block, including zero numerators. -/
theorem consistentLabels_map_weights {a a' z : Equiv.Perm (Fin n)} (ω : LowerPos n → Fin b → ℚ) :
    consistentLabels a a' z (F ∘ ω) = consistentLabels a a' z ω := by
  classical
  ext L
  rw [mem_consistentLabels, mem_consistentLabels]
  apply and_congr_right
  intro hL
  apply and_congr Iff.rfl
  constructor
  · intro h e f
    have ht := hatVal_map_weights_tests F hF ω hL e f
    exact ⟨fun hEq => ht.1.mp ((h e f).1 hEq), fun hNe => ht.2.mp ((h e f).2 hNe)⟩
  · intro h e f
    have ht := hatVal_map_weights_tests F hF ω hL e f
    exact ⟨fun hEq => ht.1.mpr ((h e f).1 hEq), fun hNe => ht.2.mpr ((h e f).2 hNe)⟩

end Counting
