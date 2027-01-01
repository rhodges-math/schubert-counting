module

public import SchubertCounting.Paper.CountingIncidencePencil
public import SchubertCounting.Paper.CountingIncidenceShears

/-!
# The incidence rows observed by the update pencil

Starting with a matrix unit in an allowed position, the numbered update
system computes the corresponding column of the incidence operator.
-/

@[expose] public section

namespace Counting.Incidence

open Matrix MulOpposite BruhatIntervals.TypeA

variable {n : ℕ} {R : Type*} [Ring R]

/-- The ordinary shear product from the backwards list of recorded steps. -/
theorem shearList_eq_steps (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (x : ℕ → R) :
    shearList σ word choices x =
      ((invSteps σ word choices).map (fun s => shear s.1 s.2.1 (x s.2.2))).reverse.prod := by
  induction word generalizing σ choices x with
  | nil => simp [shearList, invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearList, invSteps]
    | cons b choices =>
      cases b with
      | true => exact ih (σ * adjSwap i) choices x
      | false =>
        rw [shearList, invSteps, List.map_append, List.reverse_append, List.prod_append,
          List.map_map, ih]
        simp [Function.comp_def]

/-- Executing the chart schedule gives the left shear product and the
opposite-ring right inverse shear product. -/
theorem apply_schedule_matrix {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (x y : ℕ → R)
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, i < j → A i j = 0) :
    applyChanges (schedule a a' z) x y (lowerEntries A) =
      lowerEntries (shearX a z x *
        ((A.map op) * shearXInv a' z (op ∘ y)).map unop) := by
  have hop : ∀ i j, i < j → (A.map op) i j = 0 := by
    intro i j hij
    rw [Matrix.map_apply, hA _ _ hij, op_zero]
  have hY := isLowerUni_shearXInv hz' (op ∘ y)
  have hlow : ∀ i j, i < j → (((A.map op) * shearXInv a' z (op ∘ y)).map unop) i j = 0 := by
    intro i j hij
    rw [Matrix.map_apply, lower_mul hop hY.1 _ _ hij, unop_zero]
  have hcol := apply_columnSteps (chartSteps a' z) (chartSteps_lt hz') x y (A.map op) hop
  rw [show lowerEntries ((A.map op).map unop) = lowerEntries A from rfl] at hcol
  have hYprod : (chartSteps a' z |>.map (fun s => shear s.1 s.2.1 (op (-y s.2.2)))).prod =
      shearXInv a' z (op ∘ y) := by
    rw [shearXInv, shearListInv_eq_prod]
    simp only [chartSteps, Function.comp_apply, op_neg]
  rw [schedule, applyChanges_append, hcol, hYprod,
    apply_rowSteps _ (chartSteps_lt hz) _ _ _ hlow]
  rw [shearX, shearList_eq_steps]
  rfl

/-- The initial source column is the restriction of the corresponding matrix unit. -/
theorem sourceColumn_eq_single (z : Equiv.Perm (Fin n)) (j : Fin (Fintype.card (AllowedPos z))) :
    sourceColumn (R := R) z j = lowerEntries
      (single ((allowedNumber z j).val.row) ((allowedNumber z j).val.col) (1 : R)) := by
  funext e
  simp only [sourceColumn, lowerEntries, Matrix.single_apply, LowerPos.ext_iff]

private theorem single_lower (f : LowerPos n) :
    ∀ i j, i < j → (single f.row f.col (1 : R)) i j = 0 := by
  intro i j hij
  rw [Matrix.single_apply]
  apply ite_eq_right
  intro h
  have he := f.col_le_row
  rw [h.1, h.2] at he
  exact (not_le_of_gt hij) he

private theorem single_map_op (i j : Fin n) :
    (single i j (1 : R)).map op = single i j (1 : Rᵐᵒᵖ) := by
  ext r c
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- Applying the schedule to a source column gives the corresponding
column of the incidence operator. -/
theorem apply_schedule_sourceColumn {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (x y : ℕ → R)
    (j : Fin (Fintype.card (AllowedPos z))) (e : LowerPos n) :
    applyChanges (schedule a a' z) x y (sourceColumn z j) e =
      operator a a' z x y e (allowedNumber z j) := by
  rw [sourceColumn_eq_single, apply_schedule_matrix hz hz' _ _ _ (single_lower _)]
  let f := (allowedNumber z j).val
  let X := shearX a z x
  let Y := shearXInv a' z (op ∘ y)
  change (X * (((single f.row f.col (1 : R)).map op) * Y).map unop) e.row e.col =
    X e.row f.row * unop (Y f.col e.col)
  rw [single_map_op, Matrix.mul_apply, Finset.sum_eq_single f.row]
  · rw [Matrix.map_apply, single_mul_apply_same, one_mul]
  · intro i _ hi
    rw [Matrix.map_apply, single_mul_apply_of_ne _ _ _ _ _ hi _, unop_zero, mul_zero]
  · simp

/-- The observations of an incidence update system are the chosen rows
of the incidence operator, in source-column order. -/
theorem pivMinor_eq_operator {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n)
    (x : Fin (paramCount a z) → R) (y : Fin (paramCount a' z) → R) :
    (updateSystem (schedule a a' z) obs).pivMinor
        (fun t => ((schedule a a' z).get t).coefficient (extendParams x) (extendParams y)) =
      (operator a a' z (extendParams x) (extendParams y)).submatrix obs (allowedNumber z) := by
  ext i j
  change (updateSystem (schedule a a' z) obs).state _ (schedule a a' z).length
      ((lowerNumber n).symm (obs i)) j = _
  rw [updateSystem_state _ _ _ _ _ _ le_rfl, List.take_of_length_le le_rfl]
  exact apply_schedule_sourceColumn hz hz' _ _ j (obs i)

end Counting.Incidence
