module

public import SchubertCounting.SkewFields.InverseMain

/-! # Elementary representations

* `SkewFields.LinRep.oneRep`: the empty word with coefficient `1`.
* `SkewFields.LinRep.addRep`: the direct sum, representing the sum.
* `SkewFields.LinRep.scaleRep`: a scalar multiple.
* `SkewFields.LinRep.pathRep y d`: a single path spelling `y`, with coefficient `d`.

All of them preserve or have positive cycles.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup

namespace LinRep

variable {K L : Type*} [Field K]

/-- The empty word with coefficient `1`. -/
def oneRep : LinRep K L Unit := ⟨fun _ => 1, fun _ => 0, fun _ => 1⟩

/-- The function of `oneRep` is `1` at the empty word and zero elsewhere. -/
theorem eval_oneRep (w : List L) : (oneRep : LinRep K L Unit).eval w = if w = [] then 1 else 0 := by
  rcases w with _ | ⟨ℓ, w⟩
  · simp [eval, oneRep, dotProduct]
  · simp [eval, mat_cons, oneRep]

variable {σ₁ σ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]

/-- The direct sum, representing the sum of the two functions. -/
def addRep (R₁ : LinRep K L σ₁) (R₂ : LinRep K L σ₂) : LinRep K L (σ₁ ⊕ σ₂) :=
  ⟨Sum.elim R₁.start R₂.start, fun ℓ => fromBlocks (R₁.trans ℓ) 0 0 (R₂.trans ℓ),
    Sum.elim R₁.term R₂.term⟩

/-- The matrices of the direct sum are block diagonal. -/
theorem mat_addRep (R₁ : LinRep K L σ₁) (R₂ : LinRep K L σ₂) (w : List L) :
    (addRep R₁ R₂).mat w = fromBlocks (R₁.mat w) 0 0 (R₂.mat w) := by
  induction w with
  | nil => simp [fromBlocks_one]
  | cons ℓ w ih =>
    rw [mat_cons, mat_cons, mat_cons, ih]
    simp [addRep, fromBlocks_multiply]

/-- The direct sum represents the sum of the two functions. -/
theorem eval_addRep (R₁ : LinRep K L σ₁) (R₂ : LinRep K L σ₂) (w : List L) :
    (addRep R₁ R₂).eval w = R₁.eval w + R₂.eval w := by
  rw [eval, mat_addRep, addRep]
  simp [fromBlocks_mulVec, eval]

/-- A scalar multiple. -/
def scaleRep (c : K) (R : LinRep K L σ₁) : LinRep K L σ₁ := ⟨c • R.start, R.trans, R.term⟩

/-- The scalar multiple represents the scalar multiple of the function. -/
theorem eval_scaleRep (c : K) (R : LinRep K L σ₁) (w : List L) :
    (scaleRep c R).eval w = c * R.eval w := by
  simp [eval, scaleRep, mat]

section Walks

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {a : ι → ℤ}

/-- The representation of `1` has positive cycles. -/
theorem positiveCycles_oneRep : (oneRep : LinRep K (ι × Bool) Unit).PositiveCycles a := by
  rintro i w hw (_ | ⟨e, _⟩)
  · exact absurd rfl hw
  · exact absurd rfl e

omit [Fintype σ₁] [DecidableEq σ₁] in
/-- Scalar multiples preserve positive cycles. -/
theorem positiveCycles_scaleRep (c : K) {R : LinRep K (ι × Bool) σ₁} (h : R.PositiveCycles a) :
    (scaleRep c R).PositiveCycles a := h

omit [Fintype ι] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂] [LinearOrder ι] in
/-- A walk in the direct sum stays in one of the two summands. -/
theorem walk_addRep {R₁ : LinRep K (ι × Bool) σ₁} {R₂ : LinRep K (ι × Bool) σ₂}
    {x y : σ₁ ⊕ σ₂} {w : Word ι} (h : LWalk (addRep R₁ R₂).Edge x w y) :
    (∀ i, x = .inl i → ∃ j, y = .inl j ∧ LWalk R₁.Edge i w j) ∧
      (∀ i, x = .inr i → ∃ j, y = .inr j ∧ LWalk R₂.Edge i w j) := by
  induction h with
  | nil v => exact ⟨fun i e => ⟨i, e, .nil _⟩, fun i e => ⟨i, e, .nil _⟩⟩
  | @cons u v z ℓ s e _ ih =>
    refine ⟨fun i hu => ?_, fun i hu => ?_⟩
    · subst hu
      rcases v with v | v
      · obtain ⟨j, hj, hw⟩ := ih.1 v rfl
        exact ⟨j, hj, .cons e hw⟩
      · exact absurd rfl e
    · subst hu
      rcases v with v | v
      · exact absurd rfl e
      · obtain ⟨j, hj, hw⟩ := ih.2 v rfl
        exact ⟨j, hj, .cons e hw⟩

omit [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂] in
/-- The direct sum of representations with positive cycles has positive cycles. -/
theorem positiveCycles_addRep {R₁ : LinRep K (ι × Bool) σ₁} {R₂ : LinRep K (ι × Bool) σ₂}
    (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) :
    (addRep R₁ R₂).PositiveCycles a := by
  rintro (i | i) w hw hwalk
  · obtain ⟨j, hj, hw'⟩ := (walk_addRep hwalk).1 i rfl
    cases hj
    exact h₁ i w hw hw'
  · obtain ⟨j, hj, hw'⟩ := (walk_addRep hwalk).2 i rfl
    cases hj
    exact h₂ i w hw hw'

end Walks

section Path

variable [DecidableEq L] (y : List L) (d : K)

/-- The unit row at the index `k` (zero if `k` is out of range). -/
def unitRow {n : ℕ} (k : ℕ) : Fin (n + 1) → K := fun j => if (j : ℕ) = k then 1 else 0

/-- A single path spelling `y`, with coefficient `d`. -/
def pathRep : LinRep K L (Fin (y.length + 1)) :=
  ⟨unitRow 0, fun ℓ => Matrix.of fun i j => if (j : ℕ) = i + 1 ∧ y[(i : ℕ)]? = some ℓ then 1 else 0,
    d • unitRow y.length⟩

/-- The unit row at `k` times a transition of the path representation: the next unit row when the
path continues with `ℓ`, and zero otherwise. -/
theorem unitRow_vecMul_trans (k : ℕ) (ℓ : L) :
    unitRow k ᵥ* (pathRep y d).trans ℓ =
      if y[k]? = some ℓ then unitRow (n := y.length) (k + 1) else 0 := by
  funext j
  simp only [vecMul, dotProduct, unitRow, pathRep, of_apply, ite_mul, one_mul, zero_mul]
  by_cases hk : k < y.length + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => ite_eq_right fun e => hb (Fin.ext e))
      (by simp)]
    by_cases h : y[k]? = some ℓ <;> simp [h, unitRow]
  · rw [Finset.sum_eq_zero fun b _ => ite_eq_right fun e => hk (by rw [← e]; exact b.isLt)]
    rw [List.getElem?_eq_none (by omega)]
    simp

/-- The unit row at `k` times `M_w` of the path representation: the unit row at `k + |w|` when `w`
continues the path at `k`, and zero otherwise. -/
theorem unitRow_vecMul_mat (w : List L) (k : ℕ) :
    unitRow k ᵥ* (pathRep y d).mat w =
      if w <+: y.drop k then unitRow (n := y.length) (k + w.length) else 0 := by
  induction w generalizing k with
  | nil => simp
  | cons ℓ w ih =>
    rw [mat_cons, ← vecMul_vecMul, unitRow_vecMul_trans]
    by_cases hk : k < y.length
    · have hd := List.drop_eq_getElem_cons hk
      by_cases hl : y[k] = ℓ
      · have h1 : y[k]? = some ℓ := by rw [List.getElem?_eq_getElem hk, hl]
        have h2 : (ℓ :: w <+: y.drop k) ↔ (w <+: y.drop (k + 1)) := by
          rw [hd, List.cons_prefix_cons]; simp [hl]
        rw [ite_eq_left h1, ih]
        simp only [h2, List.length_cons, show k + 1 + w.length = k + (w.length + 1) by omega]
      · have h1 : y[k]? ≠ some ℓ := by rw [List.getElem?_eq_getElem hk]; simpa using hl
        have h2 : ¬ (ℓ :: w <+: y.drop k) := by
          rw [hd, List.cons_prefix_cons]; exact fun h => hl h.1.symm
        rw [ite_eq_right h1, zero_vecMul, ite_eq_right h2]
    · have h1 : y[k]? = none := List.getElem?_eq_none (by omega)
      have h2 : ¬ (ℓ :: w <+: y.drop k) := by rw [List.drop_eq_nil_of_le (by omega)]; simp
      rw [h1, ite_eq_right (by simp), zero_vecMul, ite_eq_right h2]

/-- The path representation represents the function `d` at `y` and zero elsewhere. -/
theorem eval_pathRep (w : List L) : (pathRep y d).eval w = if w = y then d else 0 := by
  rw [eval, dotProduct_mulVec, show (pathRep y d).start = unitRow 0 from rfl,
    unitRow_vecMul_mat, List.drop_zero, Nat.zero_add]
  by_cases hp : w <+: y
  · rw [ite_eq_left hp]
    simp only [pathRep, unitRow, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hl : w.length = y.length
    · rw [ite_eq_left (hp.eq_of_length hl), Finset.sum_eq_single ⟨y.length, by omega⟩
        (fun b _ hb => by rw [ite_eq_right fun e => hb (Fin.ext (e.trans hl)), zero_mul])
        (by simp)]
      simp [hl]
    · have hne : w ≠ y := fun e => hl (by rw [e])
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h₁ h₂ <;> simp_all
  · have hne : w ≠ y := fun e => hp (by rw [e])
    rw [ite_eq_right hp, zero_dotProduct, ite_eq_right hne]

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι] {a : ι → ℤ}

omit [Fintype ι] [LinearOrder ι] in
/-- A walk in the path representation advances by the length of its word. -/
theorem walk_pathRep {y : Word ι} {d : K} {i j : Fin (y.length + 1)} {w : Word ι}
    (h : LWalk (pathRep y d).Edge i w j) : (j : ℕ) = i + w.length := by
  induction h with
  | nil v => rfl
  | @cons u v z ℓ s e _ ih =>
    have : (v : ℕ) = u + 1 := by
      by_contra hn
      exact e (by simp [pathRep, hn])
    rw [ih, this, List.length_cons]
    omega

/-- The path representation has positive cycles. -/
theorem positiveCycles_pathRep (y : Word ι) (d : K) : (pathRep y d).PositiveCycles a := by
  intro i w hw hwalk
  have := walk_pathRep hwalk
  exact absurd (List.length_eq_zero_iff.mp (by omega)) hw

end Path

end LinRep

end SkewFields
