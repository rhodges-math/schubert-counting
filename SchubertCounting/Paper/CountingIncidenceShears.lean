module

public import SchubertCounting.Paper.CountingIncidenceBatch
public import SchubertCounting.Paper.CountingIncidenceOperator

/-!
# Shear products from the numbered incidence updates

A row batch is multiplication on the left. A column batch is multiplication
on the right in the opposite ring. The lower triangular support is preserved
throughout both products.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix MulOpposite

variable {n : ℕ} {R : Type*} [Ring R]

/-- Read a matrix on the lower triangular positions. -/
def lowerEntries (A : Matrix (Fin n) (Fin n) R) : LowerPos n → R :=
  fun e => A e.row e.col

/-- The initial part of a schedule is executed before its final part. -/
theorem applyChanges_append (L M : List (Change n)) (x y : ℕ → R) (v : LowerPos n → R) :
    applyChanges (L ++ M) x y v = applyChanges M x y (applyChanges L x y v) := by
  simp only [applyChanges, List.foldl_append]

/-- Executing a row batch is left multiplication by the corresponding shear. -/
theorem apply_rowChanges_mul (s : Fin n × Fin n × ℕ) (hs : s.2.1 < s.1)
    (x y : ℕ → R) (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, i < j → A i j = 0) :
    applyChanges (rowChanges s) x y (lowerEntries A) =
      lowerEntries (shear s.1 s.2.1 (x s.2.2) * A) := by
  funext e
  rw [apply_rowChanges s hs]
  unfold lowerEntries
  rw [UpdSystem.shear_mul_rect]
  by_cases hr : e.row = s.1
  · by_cases hc : e.col ≤ s.2.1
    · rw [dite_eq_left ⟨hr, hc⟩, ite_eq_left hr]
      rfl
    · rw [dite_eq_right (fun h => hc h.2), ite_eq_left hr,
        hA _ _ (lt_of_not_ge hc), mul_zero]
  · rw [dite_eq_right (fun h => hr h.1), ite_eq_right hr]

/-- Executing a column batch is right multiplication by the inverse shear
in the opposite ring. -/
theorem apply_columnChanges_mul (s : Fin n × Fin n × ℕ) (hs : s.2.1 < s.1)
    (x y : ℕ → R) (A : Matrix (Fin n) (Fin n) Rᵐᵒᵖ) (hA : ∀ i j, i < j → A i j = 0) :
    applyChanges (columnChanges s) x y (lowerEntries (A.map unop)) =
      lowerEntries ((A * shear s.1 s.2.1 (op (-y s.2.2))).map unop) := by
  funext e
  rw [apply_columnChanges s hs]
  simp only [lowerEntries, Matrix.map_apply, ColSystem.mul_shear_apply, unop_add]
  by_cases hc : e.col = s.2.1
  · by_cases hr : s.1 ≤ e.row
    · rw [dite_eq_left ⟨hc, hr⟩, ite_eq_left hc, unop_mul, unop_op]
      rfl
    · rw [dite_eq_right (fun h => hr h.2), ite_eq_left hc,
        hA _ _ (lt_of_not_ge hr), zero_mul, unop_zero]
  · rw [dite_eq_right (fun h => hc h.1), ite_eq_right hc, unop_zero]

/-- The row schedule multiplies by its shear factors on the left, from
the last applied factor back to the first. -/
theorem apply_rowSteps (L : List (Fin n × Fin n × ℕ))
    (hL : ∀ s ∈ L, s.2.1 < s.1) (x y : ℕ → R)
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, i < j → A i j = 0) :
    applyChanges (L.flatMap rowChanges) x y (lowerEntries A) =
      lowerEntries (((L.map fun s => shear s.1 s.2.1 (x s.2.2)).reverse).prod * A) := by
  induction L generalizing A with
  | nil => simp [applyChanges]
  | cons s L ih =>
    have hs := hL s List.mem_cons_self
    rw [List.flatMap_cons, applyChanges_append, apply_rowChanges_mul _ hs _ _ _ hA]
    rw [ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) _
      (lower_mul (isLowerUni_shear hs _).1 hA)]
    simp [List.reverse_cons, Matrix.mul_assoc]

/-- The column schedule multiplies by its inverse shear factors on the
right, in application order, in the opposite ring. -/
theorem apply_columnSteps (L : List (Fin n × Fin n × ℕ))
    (hL : ∀ s ∈ L, s.2.1 < s.1) (x y : ℕ → R)
    (A : Matrix (Fin n) (Fin n) Rᵐᵒᵖ) (hA : ∀ i j, i < j → A i j = 0) :
    applyChanges (L.flatMap columnChanges) x y (lowerEntries (A.map unop)) =
      lowerEntries ((A * (L.map fun s => shear s.1 s.2.1 (op (-y s.2.2))).prod).map unop) := by
  induction L generalizing A with
  | nil => simp [applyChanges]
  | cons s L ih =>
    have hs := hL s List.mem_cons_self
    rw [List.flatMap_cons, applyChanges_append, apply_columnChanges_mul _ hs _ _ _ hA]
    rw [ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) _
      (lower_mul hA (isLowerUni_shear hs _).1)]
    simp [Matrix.mul_assoc]

end Counting.Incidence
