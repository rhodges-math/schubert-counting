module

public import SchubertCounting.Paper.CountingPerturbCompareShear
public import SchubertCounting.Paper.CountingDeodharTorusMap

/-! # Ordered Deodhar shear factors for any reduced word -/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA FlagVarieties Matrix

noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "cs" => permutationCoxeterSystem n

private def expressionShearPairs (σ : Equiv.Perm (Fin n)) {word : List (Fin (n - 1))}
    (e : Subexpression word) : List (Fin n × Fin n) :=
  ((List.finRange word.length).filter fun j => !e.choiceAt j).map fun (j : Fin word.length) =>
    let π := σ * e.prefixProd cs j
    (π (letterRight word[j.val]), π (letterLeft word[j.val]))

private theorem expressionShearPairs_cons (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    {word : List (Fin (n - 1))} (e : Subexpression word) (keep : Bool) :
    expressionShearPairs σ (e.cons i keep) =
      if keep then expressionShearPairs (σ * adjSwap i) e
      else (σ (letterRight i), σ (letterLeft i)) :: expressionShearPairs σ e := by
  cases keep <;>
    simp [expressionShearPairs, List.finRange_succ, List.filter_map, List.map_map,
      Subexpression.choiceAt_cons_zero, Subexpression.choiceAt_cons_succ,
      Subexpression.prefixProd_zero, Subexpression.prefixProd_cons_succ, simple_eq_adjSwap,
      Function.comp_def, mul_assoc]

private theorem shearPairs_eq_expression (σ : Equiv.Perm (Fin n))
    {word : List (Fin (n - 1))} (e : Subexpression word) :
    shearPairs σ word e.choices = expressionShearPairs σ e := by
  induction word generalizing σ with
  | nil =>
    obtain ⟨ch, h⟩ := e
    have hc : ch = [] := List.length_eq_zero_iff.mp h
    subst ch
    simp [shearPairs, expressionShearPairs]
  | cons i word ih =>
    obtain ⟨ch, h⟩ := e
    cases ch with
    | nil => simp at h
    | cons keep ch =>
      let e' : Subexpression word := ⟨ch, by simpa using h⟩
      change shearPairs σ (i :: word) (keep :: e'.choices) = expressionShearPairs σ (e'.cons i keep)
      rw [expressionShearPairs_cons]
      cases keep <;> simp only [shearPairs, ih, Bool.false_eq_true, ↓reduceIte]

/-- The forward reading of the scan gives the omitted roots, in the order of the chosen word. -/
theorem shearPairs_scan_eq_shearRoots (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    shearPairs 1 word (backwardScan word z).2 = (shearRoots word z).map Prod.swap := by
  rw [show (backwardScan word z).2 = (scanSubexpr word z).choices from rfl,
      shearPairs_eq_expression]
  simp [expressionShearPairs, shearRoots, omittedPositions, isSelected, shearRoot, forwardPerm,
    List.map_map, Function.comp_def]

/-- The factor chart attached to the positive subexpression of a chosen reduced word. -/
def deodharWordMatrix (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) (q : ℕ → R) : Mat R :=
  factorProd word (backwardScan word z).2 q

/-- The chart is the ordered product of shears at the forward omission roots, followed by the
permutation of the lower endpoint. -/
theorem deodharWordMatrix_eq_orderedShears {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word)) (q : ℕ → R) :
    deodharWordMatrix word z q = shearProd ((shearRoots word z).map Prod.swap) q * permBlock z := by
  have h := scan_permBlock_mul_factorProd (Q := R) word z q
  rw [backwardScan_fst_eq_one hred hz, permBlock_one, Matrix.one_mul,
    shearList_eq_shearProd, shearPairs_scan_eq_shearRoots] at h
  exact h

/-- The word chart lies in the two-cell Richardson stratum over any coefficient ring. -/
theorem deodharWordMatrix_inRichardson {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word))
    (q : ℕ → R) (hq : ∀ i, IsUnit (q i)) :
    InRichardson ((cs).wordProd word) z (deodharWordMatrix word z q) := by
  have hUpper := inUpperOrbit_factorProd word (backwardScan word z).2 (length_backwardScan word z)
    q hq (leftAscents_of_isReduced hred)
  rw [← wordProd_eq_wordPerm] at hUpper
  have hLow := isLowerUni_shearList_scan (Q := R) word z q
  have hEq := scan_permBlock_mul_factorProd (Q := R) word z q
  rw [backwardScan_fst_eq_one hred hz, permBlock_one, Matrix.one_mul] at hEq
  rw [backwardScan_fst_eq_one hred hz] at hLow
  exact ⟨hUpper, _, 1, hLow, inUpperBorel_one,
      by simpa only [deodharWordMatrix, Matrix.mul_one] using hEq⟩

/-- The factors in the word chart define an invertible frame over every coefficient ring. -/
theorem deodharWordMatrix_det_isUnit {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
    (hred : (cs).IsReduced word) (hz : (cs).BruhatLE z ((cs).wordProd word)) (q : ℕ → R) :
    IsUnit (deodharWordMatrix word z q).det := by
  have hU := isLowerUni_shearList_scan (Q := R) word z q
  rw [backwardScan_fst_eq_one hred hz] at hU
  have hEq := scan_permBlock_mul_factorProd (Q := R) word z q
  rw [backwardScan_fst_eq_one hred hz, permBlock_one, Matrix.one_mul] at hEq
  change IsUnit (factorProd word (backwardScan word z).2 q).det
  rw [hEq, Matrix.det_mul]
  obtain ⟨V, -, hVU, -⟩ := hU.exists_lowerUni_inv
  have hP : (permBlock z.symm * permBlock z : Mat R) = 1 := by
    rw [permBlock_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, permBlock_one]
  exact (Matrix.isUnit_det_of_left_inverse (B := V) hVU).mul
    (Matrix.isUnit_det_of_left_inverse (B := permBlock z.symm) hP)

end

end Counting
