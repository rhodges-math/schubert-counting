module

public import SchubertCounting.SkewFields.SystemsPivot

/-! # The entries of elimination as entries of inverses

After the pivots `S` (pivot rows `I`, columns `J`), the Schur complement entry at a remaining
position `(i, j)` is an entry of the inverse of the square `SkewFields.bordSq A S i j` of size
`|S| + 2`: solve for `t, y, z` from the equations

  `t = x`, `A_{I,J} y - A_{I,j} t = 0`, `z + A_{i,J} y - A_{i,j} t = 0`,

with the single input `x` and the output `z` (`SkewFields.PivInv.bordSq_inv`). The inverse of the
pivot `X p₁ p₂` of the next step is the entry at `(p, p)` of the inverse of the pivot square
`A_{I',J'}` after the step (`SkewFields.PivInv.pivSq_inv_new`). Both squares are affine in given
letters with constant coefficients when `A` is (`SkewFields.bordSq_affine`,
`SkewFields.pivSq_affine`), so the Hankel rank bound for the entries of an inverse bounds the ranks
of these entries.
-/

@[expose] public section

namespace SkewFields

open Matrix Finset

variable {ρ κ : Type*} [DecidableEq ρ] [DecidableEq κ]

section Ring

variable {R : Type*} [Ring R]

/-- The square of size `|S| + 2` whose inverse has the Schur complement entry at the output `z` and
the input `t` (rows: equation of `t`, of `z`, of each pivot row; columns: `t`, `z`, each pivot
column). The diagonal coefficient of `t` and `z` is `u` (`1` for the matrix itself, `0` for the
coefficient matrices of the letters). -/
def bordSq (A : Matrix ρ κ R) (S : Finset (ρ × κ)) (i : ρ) (j : κ) (u : R) :
    Matrix (Option (Option S)) (Option (Option S)) R :=
  Matrix.of fun r c => match r, c with
    | none, none => u
    | none, some _ => 0
    | some none, none => -A i j
    | some none, some none => u
    | some none, some (some y) => A i y.1.2
    | some (some x), none => -A x.1.1 j
    | some (some _), some none => 0
    | some (some x), some (some y) => A x.1.1 y.1.2

omit [DecidableEq ρ] [DecidableEq κ] in
/-- The bordered square has `|S| + 2` rows. -/
theorem card_bordSq_index (S : Finset (ρ × κ)) :
    Fintype.card (Option (Option S)) = S.card + 2 := by
  simp

variable {k : Type*} [Field k] [Algebra k R] {𝔄 : Type*} [Fintype 𝔄]

omit [DecidableEq ρ] [DecidableEq κ] in
/-- The square `bordSq` is affine in the letters `L` when `A` is. -/
theorem bordSq_affine {A : Matrix ρ κ R} {A₀ : Matrix ρ κ k} {Aℓ : 𝔄 → Matrix ρ κ k}
    {L : 𝔄 → R} (hA : ∀ i j, A i j = algebraMap k R (A₀ i j) + ∑ b, algebraMap k R (Aℓ b i j) * L b)
    (S : Finset (ρ × κ)) (i : ρ) (j : κ) (r c : Option (Option S)) :
    bordSq A S i j 1 r c = algebraMap k R (bordSq A₀ S i j 1 r c) +
      ∑ b, algebraMap k R (bordSq (Aℓ b) S i j 0 r c) * L b := by
  rcases r with _ | _ | x <;> rcases c with _ | _ | y <;>
    simp [bordSq, hA, Finset.sum_neg_distrib] <;> abel

omit [DecidableEq ρ] [DecidableEq κ] in
/-- The pivot square is affine in the letters `L` when `A` is. -/
theorem pivSq_affine {A : Matrix ρ κ R} {A₀ : Matrix ρ κ k} {Aℓ : 𝔄 → Matrix ρ κ k}
    {L : 𝔄 → R} (hA : ∀ i j, A i j = algebraMap k R (A₀ i j) + ∑ b, algebraMap k R (Aℓ b i j) * L b)
    (S : Finset (ρ × κ)) (x y : S) :
    pivSq A S x y =
      algebraMap k R (pivSq A₀ S x y) + ∑ b, algebraMap k R (pivSq (Aℓ b) S x y) * L b :=
  hA _ _

end Ring

variable {E : Type*} [DivisionRing E] {A X : Matrix ρ κ E} {S : Finset (ρ × κ)}

omit [DecidableEq ρ] [DecidableEq κ] in
/-- Sums over the index of the bordered square. -/
theorem sum_option_option {S : Finset (ρ × κ)} (g : Option (Option S) → E) :
    ∑ c, g c = g none + g (some none) + ∑ y : S, g (some (some y)) := by
  rw [Fintype.sum_option, Fintype.sum_option, add_assoc]

/-- **The Schur complement entry as an inverse entry.** At a remaining position `(i, j)`, the square
`bordSq A S i j` of size `|S| + 2` has a two-sided inverse whose entry at `(z, t)` is the current
entry `X i j`. -/
theorem PivInv.bordSq_inv (h : PivInv A X S) {i : ρ} {j : κ} (hi : i ∉ pivRows S)
    (hj : j ∉ pivCols S) :
    ∃ Qi, bordSq A S i j 1 * Qi = 1 ∧ Qi * bordSq A S i j 1 = 1 ∧ Qi (some none) none = X i j := by
  have hU : IsUnit (bordSq A S i j 1) := by
    rw [isUnit_iff_mulVec_eq_zero]
    intro f hf
    have r0 := congrFun hf none
    simp only [mulVec, dotProduct, sum_option_option, bordSq, of_apply, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.zero_apply] at r0
    have hy : ∀ y ∈ S, extPiv (fun y => f (some (some y))) y = 0 := by
      refine h.ker _ fun x hx => ?_
      have rx := congrFun hf (some (some ⟨x, hx⟩))
      simp only [mulVec, dotProduct, sum_option_option, bordSq, of_apply, r0, mul_zero,
        zero_mul, zero_add, Pi.zero_apply] at rx
      rw [sum_extPiv]
      exact rx
    have hy' : ∀ y : S, f (some (some y)) = 0 := fun y => by
      simpa [extPiv, y.2] using hy y y.2
    have rz := congrFun hf (some none)
    simp only [mulVec, dotProduct, sum_option_option, bordSq, of_apply, r0, hy', mul_zero,
      one_mul, Finset.sum_const_zero, zero_add, add_zero, Pi.zero_apply] at rz
    funext c
    rcases c with _ | _ | y
    · exact r0
    · exact rz
    · exact hy' y
  obtain ⟨u, hu⟩ := hU
  set Qi : Matrix (Option (Option S)) (Option (Option S)) E := Units.val u⁻¹
  have hQ : bordSq A S i j 1 * Qi = 1 := by rw [← hu]; exact u.mul_inv
  refine ⟨Qi, hQ, by rw [← hu]; exact u.inv_mul, ?_⟩
  set v : Option (Option S) → E := fun c => Qi c none
  have r0 := congrFun (congrFun hQ none) none
  simp only [Matrix.mul_apply, sum_option_option, bordSq, of_apply, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, one_apply_eq] at r0
  have rx : ∀ x ∈ S, ∑ y ∈ S, A x.1 y.2 * extPiv (fun y => v (some (some y))) y = A x.1 j := by
    intro x hx
    have := congrFun (congrFun hQ (some (some ⟨x, hx⟩))) none
    simp only [Matrix.mul_apply, sum_option_option, bordSq, of_apply, r0, mul_one, zero_mul,
        add_zero,
      one_apply_ne (Option.some_ne_none _)] at this
    rw [sum_extPiv]
    exact (neg_add_eq_zero.1 this).symm
  have rz := congrFun (congrFun hQ (some none)) none
  simp only [Matrix.mul_apply, sum_option_option, bordSq, of_apply, r0, mul_one, one_mul,
    one_apply_ne (Option.some_ne_none _)] at rz
  obtain ⟨c, hc1, hc2⟩ := h.rowComb i hi
  set w := extPiv (fun y => v (some (some y)))
  have e : ∑ y : S, A i y.1.2 * v (some (some y)) = ∑ x ∈ S, c x * A x.1 j :=
    calc ∑ y : S, A i y.1.2 * v (some (some y)) = ∑ y ∈ S, A i y.2 * w y :=
          (sum_extPiv (fun y => A i y.2) _).symm
      _ = ∑ y ∈ S, (∑ x ∈ S, c x * A x.1 y.2) * w y :=
          Finset.sum_congr rfl fun y hy => by rw [hc1 y hy]
      _ = ∑ x ∈ S, c x * ∑ y ∈ S, A x.1 y.2 * w y := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ x ∈ S, c x * A x.1 j := Finset.sum_congr rfl fun x hx => by rw [rx x hx]
  rw [hc2 j hj, ← e, eq_sub_iff_add_eq]
  change Qi (some none) none + ∑ y : S, A i y.1.2 * Qi (some (some y)) none = A i j
  calc _ = (-A i j + Qi (some none) none + ∑ y : S, A i y.1.2 * Qi (some (some y)) none) +
        A i j := by abel
    _ = A i j := by rw [rz, zero_add]

/-- **The pivot inverse as an inverse entry.** After a step at the pivot `p`, the pivot square
`A_{I',J'}` has a two-sided inverse whose entry at `(p, p)` is `(X p₁ p₂)⁻¹`. -/
theorem PivInv.pivSq_inv_new (h : PivInv A X S) {p : ρ × κ} (hi : p.1 ∉ pivRows S)
    (hj : p.2 ∉ pivCols S) (hs : X p.1 p.2 ≠ 0) :
    ∃ Qi, pivSq A (insert p S) * Qi = 1 ∧ Qi * pivSq A (insert p S) = 1 ∧
      Qi ⟨p, mem_insert_self p S⟩ ⟨p, mem_insert_self p S⟩ = (X p.1 p.2)⁻¹ := by
  obtain ⟨u, hu⟩ := (h.step hi hj hs).isUnit_pivSq
  set Qi : Matrix (insert p S : Finset (ρ × κ)) (insert p S : Finset (ρ × κ)) E :=
    Units.val u⁻¹
  have hQ : pivSq A (insert p S) * Qi = 1 := by rw [← hu]; exact u.mul_inv
  refine ⟨Qi, hQ, by rw [← hu]; exact u.inv_mul, ?_⟩
  have hpS := not_mem_of_not_mem_pivRows hi
  set P : (insert p S : Finset (ρ × κ)) := ⟨p, mem_insert_self p S⟩
  set w := extPiv (S := insert p S) fun y => Qi y P
  have hrow : ∀ x (hx : x ∈ insert p S), ∑ y ∈ insert p S, A x.1 y.2 * w y =
      if x = p then 1 else 0 := by
    intro x hx
    have e : ∑ y ∈ insert p S, A x.1 y.2 * w y = ∑ y : (insert p S : Finset (ρ × κ)),
        A x.1 y.1.2 * Qi y P := sum_extPiv (fun y => A x.1 y.2) _
    rw [e]
    calc ∑ y : (insert p S : Finset (ρ × κ)), A x.1 y.1.2 * Qi y P =
          (pivSq A (insert p S) * Qi) ⟨x, hx⟩ P := rfl
      _ = (1 : Matrix (insert p S : Finset (ρ × κ)) (insert p S : Finset (ρ × κ)) E)
          ⟨x, hx⟩ P := by rw [hQ]
      _ = if x = p then 1 else 0 := by simp [Matrix.one_apply, P, Subtype.ext_iff]
  obtain ⟨c₀, hc₀1, hc₀2⟩ := h.rowComb p.1 hi
  have hp1 : ∑ y ∈ insert p S, A p.1 y.2 * w y = 1 := by
    rw [hrow p (mem_insert_self p S)]; simp
  have hx0 : ∀ x ∈ S, c₀ x * ∑ y ∈ insert p S, A x.1 y.2 * w y = 0 := fun x hx => by
    have hxp : x ≠ p := fun e => hpS (e ▸ hx)
    rw [hrow x (mem_insert_of_mem hx)]; simp [hxp]
  have e3 := sum_comb (A := A) (S := S) c₀ w p.1 (insert p S)
  rw [hp1, Finset.sum_eq_zero hx0, sub_zero, sum_insert hpS, ← hc₀2 p.2 hj,
    Finset.sum_eq_zero fun y hy => by rw [← hc₀1 y hy, sub_self, zero_mul], add_zero] at e3
  have : w p = Qi P P := by simp [w, extPiv, P]
  rw [← this]
  exact (inv_eq_of_mul_eq_one_right e3.symm).symm

end SkewFields
