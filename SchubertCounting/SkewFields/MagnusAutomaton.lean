module

public import SchubertCounting.SkewFields.CostOrder
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Magnus coefficients of a word by transition matrices

For a word `x = x₁ ⋯ x_L` in the letters `U_i^{±1}`, the Magnus expansion of `[x]` is the product
of the expansions `1 + ξ_i` of `U_i` and `∑_k (-ξ_i)^k` of `U_i⁻¹`. Its coefficient at a monomial
`ξ_{j₁} ⋯ ξ_{j_m}` is `α N_{j₁} ⋯ N_{j_m} β` for integer matrices on the states `0, …, L`
(`SkewFields.magnusMat`), with `α` the first unit row and `β` the all-ones column
(`SkewFields.magnus_coeff_eq`).

This is the graph of the Magnus expansion of a word: the chain of each letter, joined in word order,
with the unlabeled exits eliminated. State `t ≥ 1` means that the letter `x_t` has produced the last
variable; a variable `ξ_j` then comes from a later letter `x_s` of index `j` with sign `+1` for
`U_j` and `-1` for `U_j⁻¹` (all letters in between taking their constant term `1`), or, for
`x_t = U_j⁻¹`, from `x_t` again with sign `-1` (the chain of `∑_k (-ξ_j)^k`, folded into a loop).
The state function `SkewFields.magnusState x t` is the coefficient function of the product of the
rest of the word with the open letter (`SkewFields.openSeries`).
-/

@[expose] public section

namespace SkewFields

open NCSeries Finset

variable {ι : Type*} [LinearOrder ι]

/-- The Magnus expansion of a letter: `1 + ξ_i` for `U_i`, `∑_k (-ξ_i)^k` for `U_i⁻¹`. -/
def letterSeries : ι × Bool → NCSeries ι ℤ
  | (i, true) => 1 + X i
  | (i, false) => geomX i

/-- The expansion of a word is the product of the expansions of its letters. -/
theorem magnusSeries_mk_cons (ℓ : ι × Bool) (w : List (ι × Bool)) :
    magnusSeries (FreeGroup.mk (ℓ :: w)) = letterSeries ℓ * magnusSeries (FreeGroup.mk w) := by
  rw [show ℓ :: w = [ℓ] ++ w from rfl, ← FreeGroup.mul_mk, magnusSeries_mul]
  congr 1
  obtain ⟨i, _ | _⟩ := ℓ
  · have e : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [e, magnusSeries, map_inv, magnus_of]
    rfl
  · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, magnusSeries, magnus_of]
    rfl

/-- The sign `±1` of the letter at position `s` (zero-based) if its index is `j`, else `0`. -/
def stepCoeff (x : List (ι × Bool)) (j : ι) (s : ℕ) : ℤ :=
  match x[s]? with
  | some (i, b) => if i = j then (if b then 1 else -1) else 0
  | none => 0

/-- The loop coefficient `-1` at position `s` if the letter there is `U_j⁻¹`, else `0`. -/
def loopCoeff (x : List (ι × Bool)) (j : ι) (s : ℕ) : ℤ :=
  match x[s]? with
  | some (i, false) => if i = j then -1 else 0
  | _ => 0

/-- The entry `(t, u)` of the transition matrix of `ξ_j`: a later letter `u > t` of index `j`
with its sign, or the loop of an inverse letter `u = t`. -/
def magnusEntry (x : List (ι × Bool)) (j : ι) (t u : ℕ) : ℤ :=
  (if t < u then stepCoeff x j (u - 1) else 0) +
    (if u = t ∧ 0 < t then loopCoeff x j (t - 1) else 0)

/-- The transition matrix `N_j` on the states `0, …, L`. -/
def magnusMat (x : List (ι × Bool)) (j : ι) : Matrix (Fin (x.length + 1)) (Fin (x.length + 1)) ℤ :=
  Matrix.of fun t u => magnusEntry x j t u

/-- The open letter of state `t`: `∑_k (-ξ_i)^k` if the letter at `t` is `U_i⁻¹`, else `1`. -/
def openSeries (x : List (ι × Bool)) : ℕ → NCSeries ι ℤ
  | 0 => 1
  | s + 1 => match x[s]? with
    | some (i, false) => geomX i
    | _ => 1

/-- The coefficient function of state `t`: the open letter times the rest of the word. -/
def magnusState (x : List (ι × Bool)) (t : ℕ) (μ : List ι) : ℤ :=
  (openSeries x t * magnusSeries (FreeGroup.mk (x.drop t))).coeff μ

/-- The geometric series satisfies `G = 1 - ξ_i G`. -/
theorem geomX_eq (i : ι) : (geomX i : NCSeries ι ℤ) = 1 - X i * geomX i := by
  have := one_add_X_mul_geomX (R := ℤ) i
  rw [add_mul, one_mul] at this
  rw [← this, add_sub_cancel_right]

/-- Reading `ξ_j` from `∑_k (-ξ_i)^k S`. -/
theorem coeff_geomX_mul_cons (i j : ι) (S : NCSeries ι ℤ) (μ : List ι) :
    (geomX i * S).coeff (j :: μ) =
      S.coeff (j :: μ) - if j = i then (geomX i * S).coeff μ else 0 := by
  conv_lhs => rw [geomX_eq, sub_mul, one_mul, mul_assoc]
  rw [coeff_sub, coeff_X_mul_cons]

/-- Reading `ξ_j` from the rest of the word after position `t`. -/
theorem coeff_drop_cons (x : List (ι × Bool)) (j : ι) (μ : List ι) (t : ℕ) :
    (magnusSeries (FreeGroup.mk (x.drop t))).coeff (j :: μ) =
      ∑ s ∈ Ico t x.length, stepCoeff x j s * magnusState x (s + 1) μ := by
  induction h : x.length - t generalizing t with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega), Ico_eq_empty_of_le (by omega), sum_empty,
      ← FreeGroup.one_eq_mk, magnusSeries, map_one, Units.val_one, coeff_one,
      ite_eq_right (by simp)]
  | succ k ih =>
    have ht : t < x.length := by omega
    rw [List.drop_eq_getElem_cons ht, magnusSeries_mk_cons, sum_eq_sum_Ico_succ_bot ht,
      ← ih (t + 1) (by omega)]
    simp only [stepCoeff, magnusState, openSeries, List.getElem?_eq_getElem ht]
    obtain ⟨i, _ | _⟩ := x[t] <;> by_cases hij : i = j
    · subst hij; simp [letterSeries, coeff_geomX_mul_cons]; ring
    · simp [letterSeries, coeff_geomX_mul_cons, hij, Ne.symm hij]
    · subst hij; simp [letterSeries, add_mul, coeff_X_mul_cons]; ring
    · simp [letterSeries, add_mul, coeff_X_mul_cons, hij, Ne.symm hij]

/-- The state functions satisfy the transition equations. -/
theorem magnusState_cons (x : List (ι × Bool)) (j : ι) (μ : List ι) (t : ℕ) :
    magnusState x t (j :: μ) = ∑ s ∈ Ico t x.length, stepCoeff x j s * magnusState x (s + 1) μ +
      if 0 < t then loopCoeff x j (t - 1) * magnusState x t μ else 0 := by
  rw [← coeff_drop_cons]
  rcases t with _ | s
  · simp [magnusState, openSeries]
  · simp only [magnusState, openSeries, loopCoeff, Nat.add_sub_cancel, ite_eq_left (Nat.succ_pos s)]
    rcases x[s]? with _ | ⟨i, _ | _⟩
    · simp
    · by_cases hij : i = j
      · subst hij; simp [coeff_geomX_mul_cons]; ring
      · simp [coeff_geomX_mul_cons, hij, Ne.symm hij]
    · simp

/-- Every state function has constant term `1`. -/
theorem magnusState_nil (x : List (ι × Bool)) (t : ℕ) : magnusState x t [] = 1 := by
  rw [magnusState, coeff_mul_nil, magnusSeries_coeff_nil, mul_one]
  rcases t with _ | s
  · rfl
  · simp only [openSeries]
    rcases x[s]? with _ | ⟨i, _ | _⟩
    · rfl
    · simp [coeff_geomX]
    · rfl

/-- The transition equations in matrix form. -/
theorem sum_magnusEntry (x : List (ι × Bool)) (j : ι) (μ : List ι) (t : Fin (x.length + 1)) :
    ∑ u : Fin (x.length + 1), magnusEntry x j t u * magnusState x u μ =
      magnusState x t (j :: μ) := by
  rw [magnusState_cons, Fin.sum_univ_eq_sum_range (fun u => magnusEntry x j t u *
    magnusState x u μ)]
  simp only [magnusEntry, add_mul, sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · rw [sum_range_succ', ite_eq_right (by omega), add_zero, ← sum_filter]
    rw [show (range x.length).filter (fun s => (t : ℕ) < s + 1) = Ico (t : ℕ) x.length by
      ext s; simp; omega]
    rfl
  · rw [sum_eq_single (t : ℕ) (fun b _ hb => ite_eq_right fun h => hb h.1)
      (fun h => absurd (mem_range.2 t.2) h)]
    by_cases h0 : 0 < (t : ℕ) <;> simp [h0]

open Matrix in
/-- **The Magnus coefficients of a word**: `[ξ_μ] [x] = α N_{μ₁} ⋯ N_{μ_m} β` with `α` the first
unit row and `β` the all-ones column. -/
theorem magnus_coeff_eq (x : List (ι × Bool)) (μ : List ι) :
    (magnusSeries (FreeGroup.mk x)).coeff μ =
      ((μ.map (magnusMat x)).prod *ᵥ fun _ => 1) 0 := by
  have key : ∀ (μ : List ι) (t : Fin (x.length + 1)),
      magnusState x t μ = ((μ.map (magnusMat x)).prod *ᵥ fun _ => 1) t := by
    intro μ
    induction μ with
    | nil => intro t; simp [magnusState_nil]
    | cons j μ ih =>
      intro t
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ← sum_magnusEntry]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih u]
      rfl
  have := key μ 0
  simp only [magnusState, openSeries, List.drop_zero, one_mul, Fin.val_zero] at this
  exact this

end SkewFields
