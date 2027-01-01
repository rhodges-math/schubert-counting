module

public import SchubertCounting.Paper.CountingMarshRietschSteps

/-! # The steps of a subexpression

A subexpression of a word selects or omits each letter. Reading it from a permutation `σ`, an
omission is a `stay` step, and a selection is a `down` step when the letter is a right descent
of the current partial product and an `up` step otherwise (`stepsFrom`). The steps are valid
exactly when the subexpression is distinguished (`isDistinguished_iff_deodharValid`), every
valid list of steps arises this way (`stepsFrom_map_stepSelects`), and the prefixes of the steps
multiply to the partial products (`deodharPerm_take_stepsFrom`).
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}
local notation "cs" => permutationCoxeterSystem n

namespace MarshRietsch

/-- Whether a step selects its letter: `up` and `down` do, `stay` does not. -/
def stepSelects : DeodharStep → Bool
  | .stay => false
  | .up => true
  | .down => true

/-- The steps of a list of choices read from `σ`: an omission stays; a selection goes down at a
right descent of the current permutation and up otherwise. -/
def stepsFrom : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → List DeodharStep
  | _, [], _ => []
  | _, _ :: _, [] => []
  | σ, i :: word, true :: ch =>
      (if σ (letterRight i) < σ (letterLeft i) then .down else .up) ::
        stepsFrom (σ * adjSwap i) word ch
  | σ, _ :: word, false :: ch => .stay :: stepsFrom σ word ch

/-- There is one step for each letter. -/
theorem length_stepsFrom (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1))) (ch : List Bool)
    (h : ch.length = word.length) : (stepsFrom σ word ch).length = word.length := by
  induction word generalizing σ ch with
  | nil => simp [stepsFrom]
  | cons i word ih =>
    cases ch with
    | nil => simp at h
    | cons b ch =>
      have h' : ch.length = word.length := by simpa using h
      cases b <;> simp [stepsFrom, ih _ _ h']

/-- The steps select exactly the chosen letters. -/
theorem map_stepSelects_stepsFrom (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (ch : List Bool) (h : ch.length = word.length) :
    (stepsFrom σ word ch).map stepSelects = ch := by
  induction word generalizing σ ch with
  | nil => simp at h; simp [stepsFrom, h]
  | cons i word ih =>
    cases ch with
    | nil => simp at h
    | cons b ch =>
      have h' : ch.length = word.length := by simpa using h
      cases b with
      | false => simp [stepsFrom, stepSelects, ih _ _ h']
      | true =>
        simp only [stepsFrom, List.map_cons, ih _ _ h']
        split_ifs <;> rfl

/-- Valid steps are the steps of the choices they select. -/
theorem stepsFrom_map_stepSelects {σ : Equiv.Perm (Fin n)} {word : List (Fin (n - 1))}
    {steps : List DeodharStep} (hv : DeodharValid σ word steps)
    (hl : steps.length = word.length) : stepsFrom σ word (steps.map stepSelects) = steps := by
  induction word generalizing σ steps with
  | nil => simp at hl; simp [hl, stepsFrom]
  | cons i word ih =>
    cases steps with
    | nil => simp at hl
    | cons s steps =>
      have hl' : steps.length = word.length := by simpa using hl
      cases s with
      | up =>
        simp only [List.map_cons, stepSelects, stepsFrom, not_lt.mpr hv.1.le, ↓reduceIte,
          ih hv.2 hl']
      | stay => simp only [List.map_cons, stepSelects, stepsFrom, ih hv.2 hl']
      | down => simp only [List.map_cons, stepSelects, stepsFrom, hv.1, ↓reduceIte, ih hv.2 hl']

/-- The prefixes of the steps of a subexpression multiply to its partial products. -/
theorem deodharPerm_take_stepsFrom (σ : Equiv.Perm (Fin n)) {word : List (Fin (n - 1))}
    (e : Subexpression word) (k : ℕ) :
    deodharPerm (word.take k) ((stepsFrom σ word e.choices).take k) = e.prefixProd cs k := by
  induction word generalizing σ k with
  | nil => simp [deodharPerm, Subexpression.prefixProd, Subexpression.factors]
  | cons i word ih =>
    obtain ⟨ch, hl⟩ := e
    cases ch with
    | nil => simp at hl
    | cons keep ch =>
      have hl' : ch.length = word.length := by simpa using hl
      let d : Subexpression word := ⟨ch, hl'⟩
      change _ = (d.cons i keep).prefixProd cs k
      cases k with
      | zero => simp [deodharPerm, Subexpression.prefixProd_zero]
      | succ k =>
        rw [Subexpression.prefixProd_cons_succ]
        cases keep with
        | false =>
          change deodharPerm (word.take k) ((stepsFrom σ word ch).take k) = _
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          exact ih σ d k
        | true =>
          simp only [↓reduceIte]
          rw [simple_eq_adjSwap, ← ih (σ * adjSwap i) d k]
          change deodharPerm (i :: word.take k) ((if σ (letterRight i) < σ (letterLeft i) then
            DeodharStep.down else DeodharStep.up) :: (stepsFrom (σ * adjSwap i) word ch).take k) = _
          split_ifs <;> rfl

/-- The steps of a subexpression are valid exactly when every right descent of a partial
product, read from `σ`, forces the next letter to be selected. -/
theorem deodharValid_stepsFrom_iff (σ : Equiv.Perm (Fin n)) {word : List (Fin (n - 1))}
    (e : Subexpression word) :
    DeodharValid σ word (stepsFrom σ word e.choices) ↔
      ∀ j : Fin word.length, (cs).IsRightDescent (σ * e.prefixProd cs j.val) word[j.val] →
        e.choiceAt j = true := by
  induction word generalizing σ with
  | nil =>
    simp only [DeodharValid, true_iff]
    exact fun j => j.elim0
  | cons i word ih =>
    obtain ⟨ch, hl⟩ := e
    cases ch with
    | nil => simp at hl
    | cons keep ch =>
      have hl' : ch.length = word.length := by simpa using hl
      let d : Subexpression word := ⟨ch, hl'⟩
      have hne : σ (letterLeft i) ≠ σ (letterRight i) :=
        fun h => letterLeft_ne_letterRight i (σ.injective h)
      have hsplit : (∀ j : Fin (i :: word).length,
          (cs).IsRightDescent (σ * (d.cons i keep).prefixProd cs j.val) (i :: word)[j.val] →
            (d.cons i keep).choiceAt j = true) ↔
          ((cs).IsRightDescent σ i → keep = true) ∧
            ∀ j : Fin word.length, (cs).IsRightDescent
              (σ * (if keep then adjSwap i else 1) * d.prefixProd cs j.val) word[j.val] →
                d.choiceAt j = true := by
        constructor
        · intro h
          refine ⟨fun hd => h 0 (by simpa [Subexpression.prefixProd_zero] using hd), ?_⟩
          intro j hj
          refine h j.succ ?_
          change (cs).IsRightDescent (σ * (d.cons i keep).prefixProd cs (j.val + 1)) word[j.val]
          rw [Subexpression.prefixProd_cons_succ, simple_eq_adjSwap, ← mul_assoc]
          cases keep <;> simpa using hj
        · rintro ⟨h0, h⟩ j
          refine Fin.cases (fun hd => h0 (by simpa [Subexpression.prefixProd_zero] using hd))
            (fun j hj => h j ?_) j
          change (cs).IsRightDescent (σ * (d.cons i keep).prefixProd cs (j.val + 1)) word[j.val]
            at hj
          rw [Subexpression.prefixProd_cons_succ, simple_eq_adjSwap, ← mul_assoc] at hj
          cases keep <;> simpa using hj
      change _ ↔ ∀ j : Fin (i :: word).length,
          (cs).IsRightDescent (σ * (d.cons i keep).prefixProd cs j.val) (i :: word)[j.val] →
            (d.cons i keep).choiceAt j = true
      rw [hsplit, isRightDescent_iff_letters]
      cases keep with
      | false =>
        change σ (letterLeft i) < σ (letterRight i) ∧
          DeodharValid σ word (stepsFrom σ word d.choices) ↔ _
        rw [ih σ d]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one, imp_false, not_lt]
        exact and_congr_left' ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
      | true =>
        change DeodharValid σ (i :: word) ((if σ (letterRight i) < σ (letterLeft i) then
          DeodharStep.down else DeodharStep.up) :: stepsFrom (σ * adjSwap i) word d.choices) ↔ _
        simp only [↓reduceIte, imp_true_iff, true_and]
        split_ifs with hlt
        · exact (and_iff_right hlt).trans (ih (σ * adjSwap i) d)
        · exact (and_iff_right (lt_of_le_of_ne (not_lt.mp hlt) hne)).trans
            (ih (σ * adjSwap i) d)

/-- A subexpression is distinguished exactly when its steps from the identity are valid. -/
theorem isDistinguished_iff_deodharValid {word : List (Fin (n - 1))} (e : Subexpression word) :
    IsDistinguished cs e ↔ DeodharValid 1 word (stepsFrom 1 word e.choices) := by
  rw [deodharValid_stepsFrom_iff, isDistinguished_iff_forced]
  simp only [one_mul]
  rfl

/-- The step at a position: `stay` at an omission, and at a selection `down` or `up` according
to whether the letter is a right descent of the partial product read from `σ`. -/
theorem getElem_stepsFrom (σ : Equiv.Perm (Fin n)) {word : List (Fin (n - 1))}
    (e : Subexpression word) (k : ℕ) (hk : k < word.length)
    (hk' : k < (stepsFrom σ word e.choices).length) :
    (stepsFrom σ word e.choices)[k] =
      if e.choiceAt ⟨k, hk⟩ then
        (if (σ * e.prefixProd cs k) (letterRight word[k]) <
            (σ * e.prefixProd cs k) (letterLeft word[k]) then .down else .up)
      else .stay := by
  induction word generalizing σ k with
  | nil => simp at hk
  | cons i word ih =>
    obtain ⟨ch, hl⟩ := e
    cases ch with
    | nil => simp at hl
    | cons keep ch =>
      have hl' : ch.length = word.length := by simpa using hl
      let d : Subexpression word := ⟨ch, hl'⟩
      change _ = if (d.cons i keep).choiceAt ⟨k, hk⟩ then
        (if (σ * (d.cons i keep).prefixProd cs k) (letterRight (i :: word)[k]) <
          (σ * (d.cons i keep).prefixProd cs k) (letterLeft (i :: word)[k]) then
            DeodharStep.down else .up) else .stay
      cases k with
      | zero =>
        cases keep <;> simp [stepsFrom, Subexpression.prefixProd_zero,
          Subexpression.choiceAt_cons_zero]
      | succ k =>
        have hk2 : k < word.length := by simpa using hk
        rw [Subexpression.prefixProd_cons_succ, simple_eq_adjSwap,
          show (d.cons i keep).choiceAt ⟨k + 1, hk⟩ = d.choiceAt ⟨k, hk2⟩ from rfl]
        cases keep with
        | false =>
          change (stepsFrom σ word d.choices)[k]'(by
            rw [length_stepsFrom σ word _ hl']; exact hk2) = _
          rw [ih σ d k hk2]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.getElem_cons_succ]
        | true =>
          change (stepsFrom (σ * adjSwap i) word d.choices)[k]'(by
            rw [length_stepsFrom _ word _ hl']; exact hk2) = _
          rw [ih (σ * adjSwap i) d k hk2]
          simp [mul_assoc]

/-- A position of a subexpression is decreasing exactly when its letter is selected and is a
right descent of the preceding partial product. -/
theorem mem_negativeSteps_iff {word : List (Fin (n - 1))} (e : Subexpression word)
    (j : Fin word.length) :
    j ∈ negativeSteps cs e ↔
      e.choiceAt j = true ∧ (cs).IsRightDescent (e.prefixProd cs j.val) word[j.val] := by
  have hs := e.prefixProd_succ cs j
  change e.prefixProd cs (j.val + 1) = e.prefixProd cs j.val *
    (if e.choiceAt j then (cs).simple word[j.val] else 1) at hs
  have hsimple : (cs).simple word[j.val] ≠ 1 := by
    intro h
    have hl := congrArg (cs).length h
    simp only [(cs).length_one, (cs).length_simple] at hl
    exact one_ne_zero hl
  cases hc : e.choiceAt j with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, mul_one] at hs
    simp only [negativeSteps, Set.mem_ofPred_eq, hs, ne_eq, not_true_eq_false, and_false,
      Bool.false_eq_true, false_and]
  | true =>
    simp only [hc, ↓reduceIte] at hs
    simp only [negativeSteps, Set.mem_ofPred_eq, hs, true_and]
    constructor
    · rintro ⟨hle, -⟩
      by_contra hd
      have hl := hle.length_le
      rw [(cs).not_isRightDescent_iff.mp hd] at hl
      omega
    · intro hd
      refine ⟨((cs).bruhatStep_mul_simple_of_isRightDescent _ hd).bruhatLE, fun h => hsimple ?_⟩
      exact mul_left_cancel (h.trans (mul_one _).symm)

end MarshRietsch

end Counting
