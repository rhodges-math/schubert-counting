module

public import SchubertCounting.Paper.CountingDeodharWordFactors
public import SchubertCounting.Paper.CountingValuedChartUnique

/-! # The Bruhat obstruction to an extra omission along a positive path -/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}
local notation "cs" => permutationCoxeterSystem n

/-- A positive path has an ascending pivot at every position. If its current letter is selected,
the selected suffix product including that letter cannot be obtained by a subword of the suffix
that excludes the current letter. -/
def DeodharWordReadPath : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → Prop
  | _, [], _ => True
  | _, _ :: _, [] => True
  | σ, i :: word, keep :: ch =>
    σ (letterLeft i) < σ (letterRight i) ∧
      (keep = true → ¬ (cs).BruhatLE (adjSwap i * selPerm word ch) (wordPerm word)) ∧
      DeodharWordReadPath (if keep then σ * adjSwap i else σ) word ch

private theorem selPerm_eq_prefixProd_length {word : List (Fin (n - 1))} (e : Subexpression word) :
    selPerm word e.choices = e.prefixProd cs word.length := by
  rw [e.prefixProd_length, factors_eq_map_stepPerm, selPerm_eq_prod]

private theorem deodharWordReadPath_of_positive {word : List (Fin (n - 1))}
    (hred : (cs).IsReduced word) (e : Subexpression word) (σ : Equiv.Perm (Fin n))
    (hPos : IsDistinguished cs e ∧ IsPositive cs e)
    (hAsc : ∀ j : Fin word.length, (σ * e.prefixProd cs j) (letterLeft word[j.val]) <
      (σ * e.prefixProd cs j) (letterRight word[j.val])) :
    DeodharWordReadPath σ word e.choices := by
  induction word generalizing σ with
  | nil => trivial
  | cons i word ih =>
    obtain ⟨ch, hLen⟩ := e
    cases ch with
    | nil => simp at hLen
    | cons keep ch =>
      let d : Subexpression word := ⟨ch, by simpa using hLen⟩
      have hE : d.cons i keep = ⟨keep :: ch, hLen⟩ := rfl
      rw [← hE] at hPos hAsc ⊢
      change DeodharWordReadPath σ (i :: word) (keep :: ch)
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Fin.val_zero, Subexpression.prefixProd_zero, mul_one,
          List.getElem_cons_zero] using hAsc 0
      · intro hk
        have hBad := not_bruhatLE_of_head_selected cs rfl hred (d.cons i keep) hPos (by
          change some keep = some true
          rw [hk])
        rw [List.length_cons, Subexpression.prefixProd_cons_succ, hk] at hBad
        simp only [↓reduceIte, simple_eq_adjSwap, ← selPerm_eq_prefixProd_length,
            wordProd_eq_wordPerm] at hBad
        exact hBad
      · have hRed' : (cs).IsReduced word := by simpa using hred.drop 1
        have hPos' : IsDistinguished cs d ∧ IsPositive cs d :=
          drop_positive_distinguished cs hPos 1
        apply ih hRed' d (if keep then σ * adjSwap i else σ) hPos'
        intro j
        have h := hAsc j.succ
        change (σ * (d.cons i keep).prefixProd cs (j.val + 1)) (letterLeft word[j.val]) <
          (σ * (d.cons i keep).prefixProd cs (j.val + 1)) (letterRight word[j.val]) at h
        rw [Subexpression.prefixProd_cons_succ, simple_eq_adjSwap, ← mul_assoc] at h
        cases keep <;> simpa using h

/-- Every backward-scan choice list of a reduced word has the selected-step Bruhat obstruction. -/
theorem deodharWordReadPath_scan {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word)) :
    DeodharWordReadPath 1 word (backwardScan word z).2 :=
  let e := scanSubexpr word z
  deodharWordReadPath_of_positive hred e 1
    ⟨(scanSubexpr_eq hred hz).2.1, (scanSubexpr_eq hred hz).2.2.1⟩
    (fun j => by simpa only [one_mul, shearRoot, forwardPerm] using shearRoot_lt hred hz j)

private def stepKeeps : DeodharStep → Bool
  | .up | .down => true
  | .stay => false

private theorem deodharPerm_eq_selPerm (word : List (Fin (n - 1))) (steps : List DeodharStep) :
    deodharPerm word steps = selPerm word (steps.map stepKeeps) := by
  induction word generalizing steps with
  | nil => rfl
  | cons i word ih =>
    cases steps with
    | nil => rfl
    | cons s steps => cases s <;> simp only [deodharPerm, List.map_cons, stepKeeps, selPerm, ih]

/-- The pivot of a distinguished path is the product of a subword of the original word. -/
theorem deodharPerm_bruhatLE_wordPerm {word : List (Fin (n - 1))} {steps : List DeodharStep}
    (hred : (cs).IsReduced word) (hLen : steps.length = word.length) :
    (cs).BruhatLE (deodharPerm word steps) (wordPerm word) := by
  let e : Subexpression word := ⟨steps.map stepKeeps, by simpa using hLen⟩
  rw [← wordProd_eq_wordPerm, deodharPerm_eq_selPerm]
  exact (subexpression_subword_property cs hred rfl).mpr ⟨e, (selPerm_eq_prefixProd_length e).symm⟩

end Counting
