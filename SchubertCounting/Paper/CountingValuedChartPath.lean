module

public import SchubertCounting.Paper.CountingGenericDeodharCover

/-! # Deodhar paths over a division ring

The chart of a Richardson flag records its ascents, omissions and descents. The omission
values are those used in the three-flag tensor. A descent decreases their number by two
relative to the difference of the lengths of the two pivot permutations.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- The coefficients at the omissions, in order. The other coefficients arise at descents. -/
def omissionCoeffs : List DeodharStep → (ℕ → K) → List K
  | [], _ => []
  | .up :: steps, q => omissionCoeffs steps q
  | .stay :: steps, q => q 0 :: omissionCoeffs steps (fun j => q (j + 1))
  | .down :: steps, q => omissionCoeffs steps (fun j => q (j + 1))

omit [DivisionRing K] in
/-- Each omission contributes one coefficient. -/
theorem length_omissionCoeffs (steps : List DeodharStep) (q : ℕ → K) :
    (omissionCoeffs steps q).length = steps.count .stay := by
  induction steps generalizing q with
  | nil => rfl
  | cons s steps ih => cases s <;> simp [omissionCoeffs, ih]

/-- The coefficients at the omissions of a chart are nonzero. -/
theorem omissionCoeffs_ne_zero {steps : List DeodharStep} {q : ℕ → K}
    (h : DeodharStayNonzero steps q) {x : K} (hx : x ∈ omissionCoeffs steps q) : x ≠ 0 := by
  induction steps generalizing q with
  | nil => simp [omissionCoeffs] at hx
  | cons s steps ih =>
    cases s with
    | up => exact ih h hx
    | stay =>
      rw [omissionCoeffs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact ih h.2 hx
    | down => exact ih h hx

/-- A path along the insertion word from the identity to a lower pivot permutation. -/
structure DeodharPath (K : Type*) [DivisionRing K] {n : ℕ} (a z : Equiv.Perm (Fin n)) where
  /-- The direction chosen at each letter. -/
  steps : List DeodharStep
  /-- The coefficients of the omission and descent factors. -/
  coeff : ℕ → K
  /-- Every letter has a step. -/
  steps_length : steps.length = (insertionWord a).length
  /-- The directions respect the ascents and descents of the current lower permutation. -/
  valid : DeodharValid 1 (insertionWord a) steps
  /-- Every omitted swap has nonzero coefficient. -/
  staysNe : DeodharStayNonzero steps coeff
  /-- The lower pivot permutation is the product of the chosen exchanges. -/
  selected : deodharPerm (insertionWord a) steps = z

variable {a z : Equiv.Perm (Fin n)}

/-- The representative given by the chart path. -/
def DeodharPath.repr (p : DeodharPath K a z) : Matrix (Fin n) (Fin n) K :=
  deodharProd (insertionWord a) p.steps p.coeff

/-- Moving the selected swaps to the right yields the given lower pivot permutation. -/
theorem DeodharPath.repr_lower (p : DeodharPath K a z) :
    p.repr = deodharLower 1 (insertionWord a) p.steps p.coeff * permBlock z := by
  simpa [DeodharPath.repr, p.selected, permBlock_one] using
    permBlock_mul_deodharProd (1 : Equiv.Perm (Fin n)) (insertionWord a) p.steps p.coeff

/-- A path gives a lower-orbit representative. -/
theorem DeodharPath.inLowerOrbit (p : DeodharPath K a z) : InLowerOrbit z p.repr :=
  ⟨deodharLower 1 (insertionWord a) p.steps p.coeff, 1,
    isLowerUni_deodharLower p.valid p.coeff, inUpperBorel_one,
    by rw [Matrix.mul_one, p.repr_lower]⟩

/-- Each descent costs two omissions in the difference of the two lengths. -/
theorem DeodharPath.omissions_add_descents (p : DeodharPath K a z) :
    (omissionCoeffs p.steps p.coeff).length + 2 * p.steps.count .down =
      (permutationCoxeterSystem n).length a - (permutationCoxeterSystem n).length z := by
  have h := deodharCount_add_length p.valid p.steps_length
  rw [one_mul, p.selected, CoxeterSystem.length_one, length_insertionWord, zero_add] at h
  rw [length_omissionCoeffs]
  unfold deodharCount at h
  omega

/-- Without descents the path agrees with the backward scan for the open chart. -/
theorem DeodharPath.repr_eq_chart (p : DeodharPath K a z) (hd : p.steps.count .down = 0) :
    p.repr = chartMatrix a z p.coeff := by
  have h := backwardScan_deodhar p.valid p.steps_length hd
  rw [one_mul, p.selected] at h
  rw [DeodharPath.repr, deodharProd_eq_factorProd hd, chartMatrix, scanChoices, h]

/-- The distinguished subexpression construction gives a chart path for each Richardson flag. -/
theorem exists_deodharPath {F : Matrix (Fin n) (Fin n) K} (hF : InRichardson a z F) :
    ∃ (p : DeodharPath K a z) (b : Matrix (Fin n) (Fin n) K),
      InUpperBorel b ∧ F = p.repr * b := by
  obtain ⟨⟨b₁, b₂, hb₁, hb₂, hF1⟩, ⟨X, b₃, hX, hb₃, hF2⟩⟩ := hF
  obtain ⟨steps, q, b, hl, hv, hs, -, hb, he⟩ :=
    exists_deodharProd_stays (insertionWord a) 1 hb₁
  rw [wordPerm_insertionWord] at he
  have hFe : F = deodharProd (insertionWord a) steps q * (b * b₂) := by
    rw [hF1, he, Matrix.mul_assoc]
  have hlow := permBlock_mul_deodharProd (Q := K) 1 (insertionWord a) steps q
  rw [permBlock_one, Matrix.one_mul, one_mul] at hlow
  have hFL : F = deodharLower 1 (insertionWord a) steps q *
      permBlock (deodharPerm (insertionWord a) steps) * (b * b₂) := by
    rw [hFe, hlow]
  have hperm := perm_eq_of_lowerUni (isLowerUni_deodharLower hv q) hX (hb.mul hb₂) hb₃
    (hFL.symm.trans hF2)
  exact ⟨⟨steps, q, hl, hv, hs, hperm⟩, b * b₂, hb.mul hb₂, hFe⟩

end Counting
