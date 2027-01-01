module

public import SchubertCounting.SkewFields.InverseSeries

/-! # Concatenating factors: the restart representation

For a representation `(u, M, v)` of `r` with `u v = r(ε) = 0`, the transitions
`N_ℓ = M_ℓ (I + v u)` permit an end of a factor followed by a new start after each
letter (`SkewFields.LinRep.restart`).

Every nonempty closed walk for `N` has group product greater than the identity
(`SkewFields.LinRep.positiveCycles_restart`), given positive cycles for `M` and *positive
pieces*: every walk for `M` from a state with nonzero start to a state with nonzero terminal
entry spells a word of product greater than the identity. A walk for `N` either is a walk for
`M`, or splits into a walk for `M` ending at a nonzero terminal entry, a concatenation of
pieces, and a walk for `M` from a nonzero start (`SkewFields.LinRep.restart_walk`); a closed
walk of the second kind is a conjugate of a product of pieces.
-/

@[expose] public section

namespace SkewFields

open Matrix FreeGroup

namespace LinRep

variable {K ι σ : Type*} [Field K] [Fintype σ] [DecidableEq σ] (R : LinRep K (ι × Bool) σ)

/-- The restart transitions `N_ℓ = M_ℓ (I + v u)`. -/
def restart : LinRep K (ι × Bool) σ :=
  ⟨R.start, fun ℓ => R.trans ℓ * (1 + vecMulVec R.term R.start), R.term⟩

/-- An edge of the restart representation is an edge of `M`, or an edge of `M` to a nonzero terminal
entry followed by a new start. -/
theorem restart_edge {x y : σ} {ℓ : ι × Bool} (h : R.restart.Edge x ℓ y) :
    R.Edge x ℓ y ∨ ∃ m, R.Edge x ℓ m ∧ R.term m ≠ 0 ∧ R.start y ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  change (R.trans ℓ * (1 + vecMulVec R.term R.start)) x y = 0
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  have h₀ : R.trans ℓ x y = 0 := not_not.mp hn.1
  rw [h₀, zero_add]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [vecMulVec_apply]
  by_cases hm : R.trans ℓ x m = 0
  · rw [hm, zero_mul]
  · by_cases ht : R.term m = 0
    · rw [ht, zero_mul, mul_zero]
    · rw [hn.2 m hm ht, mul_zero, mul_zero]

variable [LinearOrder ι] [Fintype ι] {a : ι → ℤ}

/-- Positive pieces: walks from a nonzero start to a nonzero terminal entry spell words of
product greater than the identity. -/
def PositivePieces (a : ι → ℤ) : Prop :=
  ∀ i j (p : Word ι), R.start i ≠ 0 → R.term j ≠ 0 → LWalk R.Edge i p j →
    (1 : CostGroup ι a) < CostGroup.ofFreeGroup a (FreeGroup.mk p)

omit [Fintype σ] [DecidableEq σ] [Fintype ι] [LinearOrder ι] in
/-- The group element of a concatenation is the product of the group elements. -/
theorem cost_append (p q : Word ι) :
    CostGroup.ofFreeGroup a (FreeGroup.mk (p ++ q)) =
      CostGroup.ofFreeGroup a (FreeGroup.mk p) * CostGroup.ofFreeGroup a (FreeGroup.mk q) := by
  rw [← mul_mk, _root_.map_mul]

/-- The walks of the restart representation. -/
theorem restart_walk (hp : R.PositivePieces a) {x y : σ} {w : Word ι}
    (hw : LWalk R.restart.Edge x w y) :
    LWalk R.Edge x w y ∨ ∃ p s q m j, w = p ++ s ++ q ∧ LWalk R.Edge x p m ∧ R.term m ≠ 0 ∧
      1 ≤ CostGroup.ofFreeGroup a (FreeGroup.mk s) ∧ LWalk R.Edge j q y ∧ R.start j ≠ 0 := by
  induction hw with
  | nil v => exact Or.inl (.nil v)
  | @cons u z y' ℓ s' e _ ih =>
    rcases R.restart_edge e with e | ⟨m, e, hm, hz⟩
    · rcases ih with h | ⟨p, s, q, m, j, rfl, h₁, h₂, h₃, h₄, h₅⟩
      · exact Or.inl (.cons e h)
      · exact Or.inr ⟨ℓ :: p, s, q, m, j, rfl, .cons e h₁, h₂, h₃, h₄, h₅⟩
    · rcases ih with h | ⟨p, s, q, m', j, rfl, h₁, h₂, h₃, h₄, h₅⟩
      · refine Or.inr ⟨[ℓ], [], s', m, z, rfl, .singleton e, hm, le_of_eq ?_, h, hz⟩
        rw [show FreeGroup.mk ([] : Word ι) = 1 from rfl, _root_.map_one]
      · refine Or.inr ⟨[ℓ], p ++ s, q, m, j, by simp, .singleton e, hm, ?_, h₄, h₅⟩
        rw [cost_append]
        exact one_le_mul (le_of_lt (hp z m' p hz h₂ h₁)) h₃

/-- **Positive cycles of the restart representation.** -/
theorem positiveCycles_restart (hc : R.PositiveCycles a) (hp : R.PositivePieces a) :
    R.restart.PositiveCycles a := by
  intro x w hw hwalk
  rcases R.restart_walk hp hwalk with h | ⟨p, s, q, m, j, rfl, h₁, h₂, h₃, h₄, h₅⟩
  · exact hc x w hw h
  · have hqp := hp j m (q ++ p) h₅ h₂ (h₄.append h₁)
    rw [cost_append] at hqp
    set P := CostGroup.ofFreeGroup a (FreeGroup.mk p)
    set S := CostGroup.ofFreeGroup a (FreeGroup.mk s)
    set Q := CostGroup.ofFreeGroup a (FreeGroup.mk q)
    have h1 : 1 < Q * P * S := lt_of_lt_of_le hqp (le_mul_of_one_le_right' h₃)
    have h2 : 1 < Q⁻¹ * (Q * P * S) * Q := by
      have := mul_lt_mul_left (mul_lt_mul_right h1 Q⁻¹) Q
      rwa [mul_one, inv_mul_cancel] at this
    rw [cost_append, cost_append]
    convert h2 using 1
    simp only [P, S, Q]
    group

end LinRep

end SkewFields
