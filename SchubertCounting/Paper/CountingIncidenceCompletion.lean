module

public import SchubertCounting.Paper.CountingIncidencePencil

/-!
# The completed incidence pencil

The extra columns use fresh letters in the second group and enter only the
final observation equations. The update equations are the same ones used
for an individual row square.
-/

@[expose] public section

namespace Counting.Incidence

open SkewFields

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- Rows of the completed system. There is one observation for each lower position. -/
abbrev CompletionRow :=
  Fin (schedule a a' z).length ⊕ LowerPos n

/-- Columns of the completed system. Fresh variables follow the source variables. -/
abbrev CompletionColumn (d : ℕ) :=
  Fin (schedule a a' z).length ⊕ (Fin (Fintype.card (AllowedPos z)) ⊕ Fin d)

/-- The two families of letters, with one fresh second-family letter per
position in the block of extra columns. -/
abbrev CompletionLetter (d : ℕ) :=
  Fin (paramCount a z) ⊕ (Fin (paramCount a' z) ⊕ (LowerPos n × Fin d))

/-- The letters of the two original charts in the alphabet of the completed pencil. -/
def originalLetter {d : ℕ} : ChartLetter a a' z → CompletionLetter a a' z d :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

/-- A fresh letter in observation row e and extra column j. -/
def freshLetter {d : ℕ} (e : LowerPos n) (j : Fin d) : CompletionLetter a a' z d :=
  .inr (.inr (e, j))

/-- The coefficient matrices for the pencil completed by extra columns. -/
noncomputable def completedPencil {R : Type*} [Ring R] (d : ℕ)
    (l : Option (CompletionLetter a a' z d)) :
    Matrix (CompletionRow a a' z) (CompletionColumn a a' z d) R :=
  let L := schedule a a' z
  let U := updateSystem L fun j => (allowedNumber z j).val
  let original : CompletionRow a a' z → RowSquareIndex a a' z → R
    | .inl t, r => entryCoeff (originalLetter a a' z ∘ scheduleLetter a a' z)
        (fun i => (L.get i).equationSign) l (U.entry (.inl t) r)
    | .inr e, r => if l = none ∧ U.ver L.length ((lowerNumber n).symm e) = some r then 1 else 0
  fun i j => match j with
    | .inl t => original i (.inl t)
    | .inr (.inl j) => original i (.inr (.inl j))
    | .inr (.inr j) => match i with
      | .inl _ => 0
      | .inr e => if l = some (freshLetter a a' z e j) then 1 else 0

/-- Fresh variables have zero coefficient in the update equations. -/
@[simp] theorem completedPencil_update_fresh {R : Type*} [Ring R] {d : ℕ}
    (l : Option (CompletionLetter a a' z d)) (t : Fin (schedule a a' z).length) (j : Fin d) :
    (completedPencil a a' z d l : Matrix _ _ R) (.inl t) (.inr (.inr j)) = 0 := rfl

/-- After evaluation, an extra column has its prescribed fresh letter in each observation row. -/
theorem eval_completedPencil_observe_fresh_ring {k D : Type*} [Ring k] [Ring D]
    (φ : k →+* D) {d : ℕ} (v : CompletionLetter a a' z d → D) (e : LowerPos n) (j : Fin d) :
    evalOverRing φ (completedPencil a a' z d) v (.inr e) (.inr (.inr j)) =
      v (freshLetter a a' z e j) := by
  classical
  simp only [evalOverRing, completedPencil, Option.some.injEq, reduceCtorEq, ite_false,
    map_zero, zero_add]
  rw [Finset.sum_eq_single (freshLetter a a' z e j)]
  · rw [ite_eq_left rfl, map_one, one_mul]
  · intro r _ hr
    rw [ite_eq_right hr, map_zero, zero_mul]
  · simp

end Counting.Incidence
