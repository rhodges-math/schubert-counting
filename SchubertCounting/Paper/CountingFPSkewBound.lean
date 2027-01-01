module

public import SchubertCounting.Paper.CountingFPSkewElimStep

/-!
# The code width for elimination

Along the elimination on `A₀ + ∑_ℓ A_ℓ [ℓ]` with `N` rows, the entries outside
the pivot rows and columns have Hankel rank at most `s₀ = (1 + 2g)(N + 2)` and the pivot inverse at
most `(1 + 2g)(N + 1)`; by the rank bound for canonical products, the two products met in a step
have Hankel rank at most
`(1 + 2g) · 2s₀` and `(1 + 2g)((1 + 2g) · 2s₀ + s₀)`. So every Hankel rank met is at most
`Counting.SkewFP.widthD g N` (`Counting.SkewFP.stepBound_of`), and the invariant
`Counting.SkewFP.ElimInv` (pivot invariant and canonical forms of all entries) is kept by steps.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity Finset

/-- The Hankel rank bound `s₀ = (1 + 2g)(N + 2)` for remaining entries. -/
def width₀ (g N : ℕ) : ℕ := (1 + 2 * g) * (N + 2)

/-- The code width `(1 + 2g)((1 + 2g) · 2s₀ + s₀)` for elimination on `N` rows. -/
def widthD (g N : ℕ) : ℕ := (1 + 2 * g) * ((1 + 2 * g) * (2 * width₀ g N) + width₀ g N)

/-- The remaining-entry bound is within the code width. -/
theorem width₀_le_widthD (g N : ℕ) : width₀ g N ≤ widthD g N :=
  le_add_self.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The code width is at least `2`. -/
theorem two_le_widthD (g N : ℕ) : 2 ≤ widthD g N :=
  (show 2 ≤ width₀ g N from (show 2 ≤ N + 2 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))).trans (width₀_le_widthD g N)

variable {F : FieldCode} {G D : List Bool → ℕ} {z : List Bool}
  {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [DecidableEq κ] {a : Fin (G z) → ℤ}

variable (F G z) in
/-- The invariant of elimination on `A₀ + ∑_ℓ A_ℓ [ℓ]`: the pivot invariant, and a canonical
form for every entry. -/
def ElimInv (A₀ : Matrix ρ κ (F.K z)) (Aℓ : Fin (G z) × Bool → Matrix ρ κ (F.K z))
    (X : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) a)) (S : Finset (ρ × κ)) : Prop :=
  PivInv (affMat a A₀ Aℓ) X S ∧ ∀ i j, ∃ Y, IsCanonOf a Y (X i j)

variable {A₀ : Matrix ρ κ (F.K z)} {Aℓ : Fin (G z) × Bool → Matrix ρ κ (F.K z)}
  {X : Matrix ρ κ (SeriesField (F.K z) (Fin (G z)) a)} {S : Finset (ρ × κ)}

omit [Fintype ρ] in
/-- The invariant is kept by a step at an admissible pivot. -/
theorem ElimInv.step {al : ρ × κ → Bool} (h : ElimInv F G z A₀ Aℓ X S) {P : ρ × κ}
    (hA : Adm al X S P) : ElimInv F G z A₀ Aℓ (schurStep X S P) (insert P S) := by
  refine ⟨h.1.step hA.1 hA.2.1 hA.2.2.2, fun i j => ?_⟩
  obtain ⟨Yx, hx⟩ := h.2 i j
  obtain ⟨Ya, ha⟩ := h.2 i P.2
  obtain ⟨Yp, hp⟩ := h.2 P.1 P.2
  obtain ⟨Yb, hb⟩ := h.2 P.1 j
  unfold schurStep
  split_ifs
  · exact ⟨_, isCanonOf_sub hx (isCanonOf_mul (isCanonOf_mul ha (isCanonOf_inv hp hA.2.2.2)) hb)⟩
  · exact ⟨Yx, hx⟩

/-- There are `2g` signed letters. -/
theorem card_letters (g : ℕ) : Fintype.card (Fin g × Bool) = 2 * g := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **The Hankel ranks met in a step stay within `widthD`.** -/
theorem stepBound_of {al : ρ × κ → Bool} (hD : widthD (G z) (Fintype.card ρ) ≤ D z)
    (h : ElimInv F G z A₀ Aℓ X S) : StepBound F G D z al X S := by
  intro P hA i j hi hj
  rw [mem_pivRows_insert, not_or] at hi
  rw [mem_pivCols_insert, not_or] at hj
  have hS := h.1.card_le
  have hc := card_letters (G z)
  set N := Fintype.card ρ
  have h0 : width₀ (G z) N = (1 + 2 * (G z)) * (N + 2) := rfl
  have hW : widthD (G z) N =
      (1 + 2 * (G z)) * ((1 + 2 * (G z)) * (2 * width₀ (G z) N) + width₀ (G z) N) := rfl
  have ra := hankelRank_remaining_le h.1 hi.2 hA.2.1
  have rb := hankelRank_remaining_le h.1 hA.1 hj.2
  have rp := hankelRank_pivot_inv_le h.1 hA.1 hA.2.1 hA.2.2.2
  have h' := h.1.step hA.1 hA.2.1 hA.2.2.2
  have rn := hankelRank_remaining_le h' (by rw [mem_pivRows_insert, not_or]; exact hi)
    (by rw [mem_pivCols_insert, not_or]; exact hj)
  have hS' := h'.card_le
  rw [schurStep, ite_eq_left (by rw [mem_pivRows_insert, mem_pivCols_insert]; tauto)] at rn
  rw [hc] at ra rb rp rn
  obtain ⟨Ya, ha⟩ := h.2 i P.2
  obtain ⟨Yp, hp⟩ := h.2 P.1 P.2
  obtain ⟨Yb, hb⟩ := h.2 P.1 j
  have hi' := isCanonOf_inv hp hA.2.2.2
  have hm := isCanonOf_mul ha hi'
  have da := ha.dim_le_of ra
  have db := hb.dim_le_of rb
  have di := hi'.dim_le_of rp
  have m1 : hankelRank ((CentralCoeffs.free (F.K z) a).wordCoeff
      (X i P.2 * (X P.1 P.2)⁻¹)) ≤ ((1 + 2 * (G z)) * (Ya.dim + (canonInv a Yp).dim) : ℕ) := by
    have := hankelRank_mul_canon ha hi'
    rw [hc] at this
    exact_mod_cast this
  have dm := hm.dim_le_of m1
  have m2 : hankelRank ((CentralCoeffs.free (F.K z) a).wordCoeff
      (X i P.2 * (X P.1 P.2)⁻¹ * X P.1 j)) ≤
        ((1 + 2 * (G z)) * ((canonMul a Ya (canonInv a Yp)).dim + Yb.dim) : ℕ) := by
    have := hankelRank_mul_canon hm hb
    rw [hc] at this
    exact_mod_cast this
  have k1 : (1 + 2 * (G z)) * (S.card + 2) ≤ width₀ (G z) N := by rw [h0]; gcongr
  have k2 : (1 + 2 * (G z)) * (S.card + 1) ≤ width₀ (G z) N := by rw [h0]; gcongr; omega
  have k3 : (1 + 2 * (G z)) * ((insert P S).card + 2) ≤ width₀ (G z) N := by rw [h0]; gcongr
  have kw := width₀_le_widthD (G z) N
  have k4 : (1 + 2 * (G z)) * (Ya.dim + (canonInv a Yp).dim) ≤
      (1 + 2 * (G z)) * (2 * width₀ (G z) N) :=
    Nat.mul_le_mul_left _ (by have := da.trans k1; have := di.trans k2; omega)
  have k5 : (1 + 2 * (G z)) * (2 * width₀ (G z) N) ≤ widthD (G z) N := by
    rw [hW]
    exact Nat.mul_le_mul_left _ (le_add_right (Nat.le_mul_of_pos_left _ (by omega)))
  have k6 : (1 + 2 * (G z)) * ((canonMul a Ya (canonInv a Yp)).dim + Yb.dim) ≤
      widthD (G z) N := by
    rw [hW]
    exact Nat.mul_le_mul_left _ (by have := dm.trans k4; have := db.trans k1; omega)
  have cast := fun {a b : ℕ} (hab : a ≤ b) => (Nat.cast_le (α := Cardinal)).2 hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold wco
  · exact rp.trans (cast (k2.trans (kw.trans hD)))
  · exact m1.trans (cast (k4.trans (k5.trans hD)))
  · exact m2.trans (cast (k6.trans hD))
  · exact rn.trans (cast (k3.trans (kw.trans hD)))

end SkewFP

end Counting
