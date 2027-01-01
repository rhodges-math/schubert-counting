module

public import SchubertCounting.Paper.CountingRankOrdSeries
public import SchubertCounting.SkewFields.Main
public import Mathlib.Tactic.LinearCombination

/-!
# The cyclic division algebra

Define `D(v) = diag(v, σv, …, σ^{h-1} v)`, `Z e_i = e_{i+1}` (`1 ≤ i < h`), `Z e_h = z e_1`. The
matrices `∑_{j<h} D(v_j) Z^j` form a division ring. Indeed `Z^h = z I` and conjugation by `Z` acts
on the diagonals by `σ^{-1}`. In a nonzero sum the minimum of `h ord_z(v_j) + j` over nonzero terms
occurs at a unique index, so there are no zero divisors.

Over `E((z))` with a ring endomorphism `ρ` of `E` acting on coefficients (`ρ = σ^{-1}`), the ring
is described here as the matrices `X` with `Z X = ρ(X) Z` (this description makes
closure under products and inverses immediate; the sums `∑_j D(v_j) Z^j` are exactly these
matrices). The minimum of `h ord_z + (row - column)` over the nonzero entries of such an `X` is
attained on a single cyclic diagonal (`cycWt_shift`), which gives trivial kernels
(`mulVec_ne_zero_of_cycS`), hence invertibility (`isUnit_of_cycS`) and the division ring structure.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] (ρ : D →+* D) {m : ℕ}

variable (D m) in
/-- **`Z`**: `Z e_q = e_{q+1}`, `Z e_{last} = z e_0`. -/
noncomputable def cycZ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D) :=
  fun p q => if p = q + 1 then (if q = Fin.last m then piPow 1 else 1) else 0

omit [DivisionRing D] in
/-- In `Fin (m + 1)`, `p - 1` is the last element exactly when `p = 0`. -/
theorem sub_one_eq_last_iff (p : Fin (m + 1)) : p - 1 = Fin.last m ↔ p = 0 := by
  rw [sub_eq_iff_eq_add, Fin.last_add_one]

/-- The entries of `Z X`: the rows of `X` shifted down by one, the first multiplied by `z`. -/
theorem cycZ_mul_apply (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) (p q : Fin (m + 1)) :
    (cycZ D m * X) p q = (if p = 0 then piPow 1 else 1) * X (p - 1) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p - 1) (fun s _ hs => by
    have : p ≠ s + 1 := fun h => hs (by rw [h, add_sub_cancel_right])
    simp [cycZ, this]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [cycZ, sub_one_eq_last_iff]

/-- The entries of `X Z`: the columns of `X` shifted left by one, the last multiplied by `z`. -/
theorem mul_cycZ_apply (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) (p q : Fin (m + 1)) :
    (X * cycZ D m) p q = X p (q + 1) * (if q = Fin.last m then piPow 1 else 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q + 1) (fun s _ hs => by simp [cycZ, hs])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [cycZ]

/-- `ρ` on coefficients. -/
noncomputable abbrev cycMap : Laur D →+* Laur D := MNSeries.mapCoeffHom ρ

/-- **The cyclic algebra**: the matrices `X` with `Z X = ρ(X) Z`. -/
noncomputable def cycS : Subring (Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) where
  carrier := {X | cycZ D m * X = X.map (cycMap ρ) * cycZ D m}
  mul_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Matrix.map_mul, ← mul_assoc, hX, mul_assoc, hY, mul_assoc]
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Matrix.map_add _ (map_add _), mul_add, add_mul, hX, hY]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.map_zero _ (map_zero _), mul_zero, zero_mul]
  neg_mem' {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [Matrix.mul_neg, hX, ← Matrix.neg_mul]
    congr 1
    ext p q
    simp

/-- The entries of a member of the cyclic algebra. -/
theorem cycS_entry {X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)} (hX : X ∈ cycS ρ)
    (p q : Fin (m + 1)) :
    (if p + 1 = 0 then piPow 1 else 1) * X p q =
      cycMap ρ (X (p + 1) (q + 1)) * (if q = Fin.last m then piPow 1 else 1) := by
  have hX' : cycZ D m * X = X.map (cycMap ρ) * cycZ D m := hX
  have := congrFun (congrFun hX' (p + 1)) q
  rw [cycZ_mul_apply, mul_cycZ_apply, add_sub_cancel_right, Matrix.map_apply] at this
  exact this

/-- `ρ` on coefficients sends only zero to zero. -/
theorem cycMap_eq_zero {x : Laur D} : cycMap ρ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    refine laur_ext fun a => ?_
    have := congrArg (fun y => coeffL y a) h
    exact (map_eq_zero_iff ρ ρ.injective).mp this
  · rintro rfl; exact map_zero _

/-- `ρ` on coefficients preserves the order in `z`. -/
theorem ordZ_cycMap {x : Laur D} (hx : x ≠ 0) : ordZ (cycMap ρ x) = ordZ x :=
  ordZ_eq (fun j hj => by
      change ρ (coeffL x j) = 0
      rw [coeffL_lt_ordZ hj, map_zero])
    (fun h => coeffL_ordZ hx ((map_eq_zero_iff ρ ρ.injective).mp h))

/-- The order of `z` is one. -/
theorem ordZ_piPow_one : ordZ (piPow 1 : Laur D) = 1 :=
  ordZ_eq (fun j hj => by simp [coeffL_piPow, show j ≠ 1 by omega]) (by simp [coeffL_piPow])

/-- The order of `1` is zero. -/
theorem ordZ_one' : ordZ (1 : Laur D) = 0 :=
  ordZ_eq (fun j hj => by rw [← piPow_zero]; simp [coeffL_piPow, show j ≠ 0 by omega])
    (by rw [← piPow_zero]; simp [coeffL_piPow])

/-- `z` is nonzero. -/
theorem piPow_one_ne_zero : (piPow 1 : Laur D) ≠ 0 := fun h => by
  have := congrArg (fun y => coeffL y 1) h
  simp [coeffL_piPow, coeffL_zero] at this

/-- **The weight** `h ord_z(X_{pq}) + p - q` of an entry. -/
noncomputable def cycWt (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)) (p q : Fin (m + 1)) : ℤ :=
  (m + 1) * ordZ (X p q) + p - q

/-- **Shifting along a cyclic diagonal** preserves vanishing and the weight. -/
theorem cycWt_shift {X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur D)} (hX : X ∈ cycS ρ)
    (p q : Fin (m + 1)) :
    (X (p + 1) (q + 1) = 0 ↔ X p q = 0) ∧
      (X p q ≠ 0 → cycWt X (p + 1) (q + 1) = cycWt X p q) := by
  have he := cycS_entry ρ hX p q
  have hA : (if p + 1 = 0 then piPow 1 else 1 : Laur D) ≠ 0 := by
    split_ifs; exacts [piPow_one_ne_zero, one_ne_zero]
  have hB : (if q = Fin.last m then piPow 1 else 1 : Laur D) ≠ 0 := by
    split_ifs; exacts [piPow_one_ne_zero, one_ne_zero]
  have hzero : X (p + 1) (q + 1) = 0 ↔ X p q = 0 := by
    constructor
    · intro h
      rw [h, map_zero, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hA
    · intro h
      rw [h, mul_zero, eq_comm, mul_eq_zero] at he
      exact (cycMap_eq_zero ρ).mp (he.resolve_right hB)
  refine ⟨hzero, fun hpq => ?_⟩
  have h' : X (p + 1) (q + 1) ≠ 0 := fun h => hpq (hzero.mp h)
  have ho := congrArg ordZ he
  rw [(ordZ_mul hA hpq).1, (ordZ_mul ((cycMap_eq_zero ρ).not.mpr h') hB).1,
    ordZ_cycMap ρ h'] at ho
  have hp1 : p + 1 = 0 ↔ p = Fin.last m := by
    rw [← Fin.last_add_one]; exact add_left_injective 1 |>.eq_iff
  simp only [hp1] at ho
  unfold cycWt
  rw [Fin.val_add_one, Fin.val_add_one]
  by_cases hp : p = Fin.last m <;> by_cases hq : q = Fin.last m <;>
    simp only [hp, hq, ↓reduceIte, ordZ_piPow_one, ordZ_one'] at ho ⊢
  all_goals (try simp only [Fin.val_last])
  all_goals push_cast
  all_goals linear_combination (-(↑m + 1 : ℤ)) * ho

end Counting
