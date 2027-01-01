module

public import SchubertCounting.Paper.CountingLatticeSquareChart
public import SchubertCounting.Paper.CountingPerturbUpdate

/-!
# The incidence update schedule

Each shear is expanded into its changed lower triangular coordinates. Each
new coordinate is a separate variable and all changes from one shear use its
single Deodhar parameter. The column schedule and the row schedule both read
their charts backwards.
-/

@[expose] public section

namespace Counting.Incidence

open BruhatIntervals.TypeA

variable {n : ℕ}

private theorem invSteps_length_eq (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (hl : word.length = choices.length) :
    (invSteps σ word choices).length = choices.count false := by
  induction word generalizing σ choices with
  | nil => cases choices <;> simp_all [invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp at hl
    | cons b choices =>
      have hlen : word.length = choices.length := by simpa using hl
      cases b <;> simp [invSteps, ih _ _ hlen]

/-- The recorded chart contains one shear for each Deodhar parameter. -/
theorem chartSteps_length (a z : Equiv.Perm (Fin n)) :
    (chartSteps a z).length = paramCount a z :=
  invSteps_length_eq _ _ _ (length_scanChoices a z).symm

private theorem invSteps_lt_scan (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    ∀ st ∈ invSteps (backwardScan word z).1 word (backwardScan word z).2, st.2.1 < st.1 := by
  induction word with
  | nil => simp [invSteps]
  | cons i word ih =>
    rw [backwardScan_cons, scanStep]
    split_ifs with h
    · simp only [invSteps]
      rw [mul_assoc, adjSwap, Equiv.swap_mul_self, mul_one]
      exact ih
    · intro st hst
      simp only [invSteps, List.mem_append, List.mem_map, List.mem_singleton] at hst
      rcases hst with ⟨st', h', rfl⟩ | rfl
      · exact ih st' h'
      · refine lt_of_le_of_ne (not_lt.mp h) ?_
        exact (root_ne (backwardScan word z).1 i).symm

/-- For a positive distinguished subexpression every recorded shear is below the diagonal. -/
theorem chartSteps_lt {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    ∀ st ∈ chartSteps a z, st.2.1 < st.1 := by
  simpa only [chartSteps, scanChoices, (insertion_shears a z hz).1] using
    invSteps_lt_scan (insertionWord a) z

/-- A single changed coordinate, with the index in the appropriate chart's parameter list. -/
structure Change (n : ℕ) where
  /-- The position being changed. -/
  target : LowerPos n
  /-- The supplying position. -/
  source : LowerPos n
  /-- Row parameters are on the left, and column parameters are on the right. -/
  parameter : ℕ ⊕ ℕ
  /-- A shear never uses its own target as a source. -/
  source_ne : source ≠ target

/-- The changes in row c from row p, in increasing column order. -/
def rowChanges (st : Fin n × Fin n × ℕ) : List (Change n) :=
  (List.finRange n).filterMap fun j =>
    if h : st.2.1 < st.1 ∧ j ≤ st.2.1 then
      some ⟨LowerPos.mk st.1 j (h.2.trans h.1.le), LowerPos.mk st.2.1 j h.2,
        .inl st.2.2, fun e => (ne_of_lt h.1) (congrArg LowerPos.row e)⟩
    else none

/-- The changes in column p from column c, in increasing row order. -/
def columnChanges (st : Fin n × Fin n × ℕ) : List (Change n) :=
  (List.finRange n).filterMap fun i =>
    if h : st.2.1 < st.1 ∧ st.1 ≤ i then
      some ⟨LowerPos.mk i st.2.1 (h.1.le.trans h.2), LowerPos.mk i st.1 h.2,
        .inr st.2.2, fun e => (ne_of_gt h.1) (congrArg LowerPos.col e)⟩
    else none

/-- Column updates followed by row updates, with both charts read in reverse order. -/
def schedule (a a' z : Equiv.Perm (Fin n)) : List (Change n) :=
  (chartSteps a' z).flatMap columnChanges ++ (chartSteps a z).flatMap rowChanges

private theorem length_flatMap_le (L : List α) (f : α → List β) (k : ℕ)
    (h : ∀ e, (f e).length ≤ k) : (L.flatMap f).length ≤ k * L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simpa [Nat.mul_succ, Nat.add_comm] using Nat.add_le_add (h e) ih

/-- There are at most n coordinate changes per Deodhar parameter. -/
theorem schedule_length_le (a a' z : Equiv.Perm (Fin n)) :
    (schedule a a' z).length ≤ n * numParams a a' z := by
  have hC := length_flatMap_le (chartSteps a' z) columnChanges n fun e =>
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have hR := length_flatMap_le (chartSteps a z) rowChanges n fun e =>
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  rw [schedule, List.length_append, numParams, Nat.mul_add,
    ← chartSteps_length a z, ← chartSteps_length a' z]
  omega

/-- The numbering of the lower triangular positions in matrix row order. -/
noncomputable def lowerNumber (n : ℕ) : Fin (numLower n) ≃o LowerPos n :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- The numbering of the source positions in matrix column order. -/
noncomputable def allowedNumber (z : Equiv.Perm (Fin n)) :
    Fin (Fintype.card (AllowedPos z)) ≃o AllowedPos z :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- The coordinate update system with observations on a chosen row square. -/
noncomputable def updateSystem {z : Equiv.Perm (Fin n)} (S : List (Change n))
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n) :
    UpdSystem (numLower n) S.length (Fintype.card (AllowedPos z)) 0 where
  tgt i := (lowerNumber n).symm (S.get i).target
  src i := (lowerNumber n).symm (S.get i).source
  tgt_ne i := (lowerNumber n).symm.injective.ne (S.get i).source_ne.symm
  place i := (lowerNumber n).symm ((allowedNumber z i).val)
  place_inj := fun _ _ h => (allowedNumber z).injective
    (Subtype.ext ((lowerNumber n).symm.injective h))
  piv i := (lowerNumber n).symm (obs i)
  obs := Fin.elim0

/-- A row update uses x, and an inverse column update uses the negative of y. -/
def Change.coefficient {R : Type*} [Ring R] (x y : ℕ → R) (c : Change n) : R :=
  c.parameter.elim x fun i => -y i

end Counting.Incidence
