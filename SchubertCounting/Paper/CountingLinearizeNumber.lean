module

public import SchubertCounting.Paper.CountingLinearizeChart
public import SchubertCounting.Paper.CountingMembershipCode

/-! # Numbering the unknowns and the equations of `Lin(Σ)`

The `t` unknowns of `Lin(Σ)` are numbered `0, …, t - 1` in order of introduction: the entries
`g_p` in the order of the lower positions, then the unknown of each update. The equations are
numbered in the same way: first the equation at each lower position `p` (the anchor equation
`g_p = T_p` if `p ∈ I_w`, the prescribed zero `r_p = 0` otherwise), then the equation of each
update.

* `unkNum`, `unkFin`: the number of an unknown.
* `eqnOf`: the equations, as the lower positions and the updates.
* `eqnNum`, `eqnFin`: the number of an equation.
-/

@[expose] public section

namespace Counting.Linearize

variable {n mF mG : ℕ}

/-- The number of an unknown: the index of `p` for `g_p`, and `N + k` for the unknown of the
update `k`. -/
noncomputable def unkNum (U : List (Upd n mF mG)) : Unk U → ℕ
  | .inl p => (posIdx n p).val
  | .inr k => numLower n + k.val

/-- **The numbering of the unknowns**, in order of introduction. -/
noncomputable def unkFin (U : List (Upd n mF mG)) : Unk U ≃ Fin (numLower n + U.length) :=
  (Equiv.sumCongr (posIdx n).toEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- The number of an unknown in `unkFin`. -/
theorem unkFin_val (U : List (Upd n mF mG)) (x : Unk U) : (unkFin U x).val = unkNum U x := by
  rcases x with p | k
  · simp [unkFin, unkNum]
  · simp [unkFin, unkNum]

/-- Distinct unknowns have distinct numbers. -/
theorem unkNum_injective (U : List (Upd n mF mG)) : Function.Injective (unkNum U) :=
  fun x y h => (unkFin U).injective (Fin.ext ((unkFin_val U x).trans (h.trans
    (unkFin_val U y).symm)))

/-- **The equations of `Lin(Σ)`** as the lower positions and the updates: the anchor equation
or the prescribed zero at a lower position, and the equation of an update. -/
def eqnOf (z : Equiv.Perm (Fin n)) (U : List (Upd n mF mG)) :
    LowerPos n ⊕ Fin U.length ≃ Eqn z U where
  toFun
    | .inl p => if h : z.symm p.row ≤ z.symm p.col then .inl (.inl ⟨p, h⟩) else .inr ⟨p, h⟩
    | .inr k => .inl (.inr k)
  invFun
    | .inl (.inl f) => .inl f.1
    | .inl (.inr k) => .inr k
    | .inr p => .inl p.1
  left_inv := by
    rintro (p | k)
    · by_cases h : z.symm p.row ≤ z.symm p.col
      · simp only [dite_eq_left h]
      · simp only [dite_eq_right h]
    · rfl
  right_inv := by
    rintro ((f | k) | p)
    · simp only [dite_eq_left f.2]
      rfl
    · rfl
    · simp only [dite_eq_right p.2]
      rfl

/-- The number of an equation: the index of `p` for the equation at the lower position `p`,
and `N + k` for the equation of the update `k`. -/
noncomputable def eqnNum (z : Equiv.Perm (Fin n)) (U : List (Upd n mF mG)) : Eqn z U → ℕ
  | .inl (.inl f) => (posIdx n f.1).val
  | .inl (.inr k) => numLower n + k.val
  | .inr p => (posIdx n p.1).val

/-- **The numbering of the equations.** -/
noncomputable def eqnFin (z : Equiv.Perm (Fin n)) (U : List (Upd n mF mG)) :
    Eqn z U ≃ Fin (numLower n + U.length) :=
  (eqnOf z U).symm.trans (unkFin U)

/-- The number of an equation in `eqnFin`. -/
theorem eqnFin_val (z : Equiv.Perm (Fin n)) (U : List (Upd n mF mG)) (e : Eqn z U) :
    (eqnFin z U e).val = eqnNum z U e := by
  rcases e with (f | k) | p
  · exact unkFin_val U (.inl f.1)
  · exact unkFin_val U (.inr k)
  · exact unkFin_val U (.inl p.1)

end Counting.Linearize
