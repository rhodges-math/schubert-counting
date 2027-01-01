module

public import SchubertCounting.SchubertHardness.VerifierEncoding
public import SchubertCounting.SchubertIntersections.Coefficient
public import SchubertCounting.Encodings.PermutationCodeCorrectness
public import SchubertCounting.Encodings.PermutationCodeValidation

/-! # Every permutation triple has its prescribed input code

Canonical binary list encoding recovers the rank and every permutation value.
The coefficient of the parsed triple is therefore the original coefficient,
including degree-incompatible inputs.
-/

@[expose] public section

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming SchubertIntersections

/-- Translating the external code recovers the evaluator's zero-based triple. -/
theorem inputTriple_inputCode_ofFn {n : ℕ} (hn : 0 < n)
    (f : Fin 3 → Equiv.Perm (Fin n)) (s : ℕ) :
    inputTriple (inputCode (List.ofFn (fun i => (f 0 i).val))
      (List.ofFn (fun i => (f 1 i).val)) (List.ofFn (fun i => (f 2 i).val)) s) =
    encodeTriple (List.ofFn (fun i => (f 0 i).val))
      (List.ofFn (fun i => (f 1 i).val)) (List.ofFn (fun i => (f 2 i).val)) := by
  simp only [inputTriple_inputCode, List.length_ofFn, List.map_ofFn]
  exact paperTripleToInternal_permutationCode hn f

/-- Encoding the values of three permutations recovers their common rank. -/
theorem inputRank_inputCode_ofFn {n : ℕ} (hn : 0 < n)
    (f : Fin 3 → Equiv.Perm (Fin n)) (s : ℕ) :
    inputRank (inputCode (List.ofFn (fun i => (f 0 i).val))
      (List.ofFn (fun i => (f 1 i).val)) (List.ofFn (fun i => (f 2 i).val)) s) = n := by
  rw [inputRank, inputTriple_inputCode_ofFn hn, inputDimension,
    tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
  simp only [listOf_zero, List.length_ofFn]

/-- Each decoded permutation is the original one, with its recovered rank transported. -/
theorem inputPermutation_inputCode_ofFn_heq {n : ℕ} (f : Fin 3 → Equiv.Perm (Fin n))
    (word : Fin 3)
    (h : ValidPermutationTriple
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val)))) :
    HEq (inputPermutation word
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val))) h) (f word) := by
  have hparse (m : ℕ) (hm : m = n)
      (hp : BoundedPermutationList m word.val
        (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
          (List.ofFn (fun i => (f 2 i).val)))) :
      HEq (parsedPermutation m word.val
        (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
          (List.ofFn (fun i => (f 2 i).val))) hp) (f word) := by
    subst m
    exact heq_of_eq (parsedPermutation_encodeTriple_ofFn f word hp)
  apply hparse
  rw [inputDimension, tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
  simp only [listOf_zero, List.length_ofFn]

/-- A canonical input's parsed coefficient equals the coefficient of its source triple. -/
theorem schubertCoefficient_inputCode_ofFn {n : ℕ} (f : Fin 3 → Equiv.Perm (Fin n))
    (h : ValidPermutationTriple
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val)))) :
    schubertCoefficient
      (inputPermutation 0 (encodeTriple (List.ofFn (fun i => (f 0 i).val))
        (List.ofFn (fun i => (f 1 i).val)) (List.ofFn (fun i => (f 2 i).val))) h)
      (inputPermutation 1 (encodeTriple (List.ofFn (fun i => (f 0 i).val))
        (List.ofFn (fun i => (f 1 i).val)) (List.ofFn (fun i => (f 2 i).val))) h)
      (inputPermutation 2 (encodeTriple (List.ofFn (fun i => (f 0 i).val))
        (List.ofFn (fun i => (f 1 i).val)) (List.ofFn (fun i => (f 2 i).val))) h) =
      schubertCoefficient (f 0) (f 1) (f 2) := by
  have htransport (m : ℕ) (hm : m = n) (u v w : Equiv.Perm (Fin m))
      (hu : HEq u (f 0)) (hv : HEq v (f 1)) (hw : HEq w (f 2)) :
      schubertCoefficient u v w = schubertCoefficient (f 0) (f 1) (f 2) := by
    subst m
    rw [eq_of_heq hu, eq_of_heq hv, eq_of_heq hw]
  apply htransport
  · rw [inputDimension, tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
    simp only [listOf_zero, List.length_ofFn]
  · exact inputPermutation_inputCode_ofFn_heq f 0 h
  · exact inputPermutation_inputCode_ofFn_heq f 1 h
  · exact inputPermutation_inputCode_ofFn_heq f 2 h

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  SchubertIntersections.schubertCoefficient inputPermutation

/-- A exact external permutation encoding counts the original Schubert coefficient. -/
theorem schubertCoefficient_inputCode {n : ℕ} (hn : 0 < n)
    (f : Fin 3 → Equiv.Perm (Fin n)) :
    schubert (permutationCode n (List.ofFn fun i => (f 0 i).val + 1)
      (List.ofFn fun i => (f 1 i).val + 1) (List.ofFn fun i => (f 2 i).val + 1)) =
      schubertCoefficient (f 0) (f 1) (f 2) := by
  unfold schubert
  rw [paperTripleToInternal_permutationCode hn f]
  unfold decodedCoefficient
  rw [dite_eq_left (validPermutationTriple_encodeTriple_ofFn f)]
  exact schubertCoefficient_inputCode_ofFn f (validPermutationTriple_encodeTriple_ofFn f)

end Sandwich
