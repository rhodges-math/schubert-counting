module

public import SchubertCounting.Paper.CountingIncidenceCompletion
public import SchubertCounting.Paper.CountingIncidenceRealize

/-!
# Evaluating the completed pencil

The original columns retain their update and observation coefficients. The
observation row applied to the solution for a source column reads the value
of the final version at that position.
-/

@[expose] public section

namespace Counting.Incidence

open SkewFields Matrix

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- The update system with the support positions as its listed pivot rows. -/
noncomputable def supportUpdateSystem :
    UpdSystem (numLower n) (schedule a a' z).length (Fintype.card (AllowedPos z)) 0 :=
  updateSystem (schedule a a' z) fun j => (allowedNumber z j).val

/-- Include a version or source column in the completed system. -/
def originalColumn {d : ℕ} : RowSquareIndex a a' z → CompletionColumn a a' z d
  | .inl t => .inl t
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr o) => o.elim0

/-- The row parameters read from a substitution for the completed pencil. -/
def completionX {R : Type*} {d : ℕ} (v : CompletionLetter a a' z d → R)
    (i : Fin (paramCount a z)) : R := v (.inl i)

/-- The column parameters read from a substitution for the completed pencil. -/
def completionY {R : Type*} {d : ℕ} (v : CompletionLetter a a' z d → R)
    (j : Fin (paramCount a' z)) : R := v (.inr (.inl j))

/-- The coefficient of the supplying variable at each update. -/
def completionUpdates {R : Type*} [Ring R] {d : ℕ} (v : CompletionLetter a a' z d → R)
    (t : Fin (schedule a a' z).length) : R :=
  ((schedule a a' z).get t).coefficient (extendParams (completionX a a' z v))
    (extendParams (completionY a a' z v))

private theorem eval_entryCoeff {k D α : Type*} [Ring k] [Ring D]
    [Fintype α] [DecidableEq α] {m : ℕ} (φ : k →+* D) (index : Fin m → α)
    (sign : Fin m → k) (v : α → D) (e : UpdSystem.UEntry m) :
    φ (entryCoeff index sign none e) + ∑ l, φ (entryCoeff index sign (some l) e) * v l =
      match e with
      | .zero => 0
      | .one => 1
      | .neg => -1
      | .par t => φ (sign t) * v (index t) := by
  cases e with
  | zero => simp [entryCoeff]
  | one => simp [entryCoeff]
  | neg => simp [entryCoeff]
  | par t =>
    simp only [entryCoeff, reduceCtorEq, ite_false, map_zero, zero_add, Option.some.injEq]
    rw [Finset.sum_eq_single (index t)]
    · rw [ite_eq_left rfl]
    · intro l _ hl
      rw [ite_eq_right hl, map_zero, zero_mul]
    · simp

section Ring

variable {k D : Type*} [Ring k] [Ring D]

/-- An update equation has the same original-column entries before and after completion. -/
theorem eval_completed_update_original_ring (φ : k →+* D) {d : ℕ}
    (v : CompletionLetter a a' z d → D) (t : Fin (schedule a a' z).length)
    (r : RowSquareIndex a a' z) :
    evalOverRing φ (completedPencil a a' z d) v (.inl t) (originalColumn a a' z r) =
      (supportUpdateSystem a a' z).square (completionUpdates a a' z v) (.inl t) r := by
  let U := supportUpdateSystem a a' z
  let idx := originalLetter (d := d) a a' z ∘ scheduleLetter a a' z
  let sgn : Fin (schedule a a' z).length → k := fun i => ((schedule a a' z).get i).equationSign
  have hb (l : Option (CompletionLetter a a' z d)) :
      (completedPencil a a' z d l : Matrix _ _ k) (.inl t) (originalColumn a a' z r) =
        entryCoeff idx sgn l (U.entry (.inl t) r) := by
    rcases r with i | j | o
    · rfl
    · rfl
    · exact o.elim0
  change φ (completedPencil a a' z d none (.inl t) (originalColumn a a' z r)) +
      ∑ l, φ (completedPencil a a' z d (some l) (.inl t) (originalColumn a a' z r)) * v l =
    UpdSystem.UEntry.eval (completionUpdates a a' z v) (U.entry (.inl t) r)
  simp only [hb, eval_entryCoeff]
  cases he : U.entry (.inl t) r with
  | zero => rfl
  | one => rfl
  | neg => rfl
  | par i =>
    simp only [UpdSystem.UEntry.eval]
    have hv (l : ChartLetter a a' z) :
        v (originalLetter a a' z l) =
          Sum.elim (completionX a a' z v) (completionY a a' z v) l := by
      cases l <;> rfl
    change φ (((schedule a a' z).get i).equationSign) *
      v (originalLetter a a' z (scheduleLetter a a' z i)) = -completionUpdates a a' z v i
    rw [hv]
    exact equationSign_mul_letter φ a a' z (completionX a a' z v) (completionY a a' z v) i

/-- The observation equations read the final version of their lower position. -/
theorem eval_completed_observe_original_ring (φ : k →+* D) {d : ℕ}
    (v : CompletionLetter a a' z d → D) (e : LowerPos n) (r : RowSquareIndex a a' z) :
    evalOverRing φ (completedPencil a a' z d) v (.inr e) (originalColumn a a' z r) =
      if (supportUpdateSystem a a' z).ver (schedule a a' z).length
        ((lowerNumber n).symm e) = some r then 1 else 0 := by
  let U := supportUpdateSystem a a' z
  have hc (l : Option (CompletionLetter a a' z d)) :
      (completedPencil a a' z d l : Matrix _ _ k) (.inr e) (originalColumn a a' z r) =
        if l = none ∧ U.ver (schedule a a' z).length ((lowerNumber n).symm e) = some r
        then 1 else 0 := by
    rcases r with i | j | o
    · rfl
    · rfl
    · exact o.elim0
  by_cases h : U.ver (schedule a a' z).length ((lowerNumber n).symm e) = some r <;>
    simp [evalOverRing, hc, h, U]

/-- Evaluating an observation on a solved source column gives the
corresponding entry of the incidence operator. -/
theorem eval_completed_observe_source_ring {d : ℕ}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    (φ : k →+* D) (v : CompletionLetter a a' z d → D)
    (e : LowerPos n) (j : Fin (Fintype.card (AllowedPos z))) :
    let U := supportUpdateSystem a a' z
    let Q := evalOverRing φ (completedPencil a a' z d) v
    (∑ t : Fin (schedule a a' z).length,
      Q (.inr e) (.inl t) * U.sol (completionUpdates a a' z v) (.inl t) j) +
      Q (.inr e) (.inr (.inl j)) =
        operator a a' z (extendParams (completionX a a' z v))
          (extendParams (completionY a a' z v)) e (allowedNumber z j) := by
  dsimp only
  let U := supportUpdateSystem a a' z
  let q := completionUpdates a a' z v
  let h := U.ver (schedule a a' z).length ((lowerNumber n).symm e)
  have hobs (r : RowSquareIndex a a' z) :
      evalOverRing φ (completedPencil a a' z d) v (.inr e) (originalColumn a a' z r) =
        if h = some r then 1 else 0 := eval_completed_observe_original_ring a a' z φ v e r
  have hv : U.state q (schedule a a' z).length ((lowerNumber n).symm e) j =
      operator a a' z (extendParams (completionX a a' z v))
        (extendParams (completionY a a' z v)) e (allowedNumber z j) := by
    change (updateSystem (schedule a a' z) (fun i => (allowedNumber z i).val)).state
      (fun i => ((schedule a a' z).get i).coefficient (extendParams (completionX a a' z v))
        (extendParams (completionY a a' z v))) (schedule a a' z).length
        ((lowerNumber n).symm e) j = _
    rw [updateSystem_state _ _ _ _ _ _ le_rfl, List.take_of_length_le le_rfl]
    exact apply_schedule_sourceColumn hz hz' _ _ j e
  rw [← hv, U.state_eq_holder q le_rfl]
  have h₁ (t : Fin (schedule a a' z).length) :
      evalOverRing φ (completedPencil a a' z d) v (.inr e) (.inl t) =
        if h = some (.inl t) then 1 else 0 := hobs (.inl t)
  have h₂ : evalOverRing φ (completedPencil a a' z d) v (.inr e) (.inr (.inl j)) =
        if h = some (.inr (.inl j)) then 1 else 0 := hobs (.inr (.inl j))
  change (∑ t, evalOverRing φ (completedPencil a a' z d) v (.inr e) (.inl t) *
      U.sol q (.inl t) j) + _ = U.holderVal q h j
  simp only [h₁, h₂]
  rcases h with _ | t | i | o
  · simp [UpdSystem.holderVal]
  · simp [UpdSystem.holderVal, ite_mul, Finset.sum_ite_eq]
  · simp [UpdSystem.holderVal, UpdSystem.sol]
  · exact o.elim0

end Ring

section DivisionRing

variable {k D : Type*} [DivisionRing k] [DivisionRing D]

end DivisionRing

end Counting.Incidence
