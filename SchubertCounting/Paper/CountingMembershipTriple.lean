module

public import SchubertCounting.Paper.CountingMembershipVerifier
public import SchubertCounting.Paper.CountingMembershipLabel
public import SchubertCounting.Paper.CountingGenericCountLength
public import SchubertCounting.Encodings.PermutationCodeValidation
public import SchubertCounting.BruhatIntervals.Permutations.RankCriterion
public import SchubertCounting.Paper.CountingDifferentialInvert

/-!
# The triple read from a valid input (§6.4)

For a valid input `x` the verifier's quantities are those of the triple `(u, v; w)` it encodes:
`x` is the input code of the triple (`eq_tripleCode`), the inversion counts are the lengths
(`invCount_eq_length`), and the prefix counts give the rank criterion of Bruhat order
(`bruhatTest_iff`, [BB05, Theorem 2.1.5], `BruhatIntervals.TypeA.permutation_bruhat_iff_ranks`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich BruhatIntervals.TypeA

/-- Permutation `k` (`0, 1, 2` for `u, v, w`) of a valid input. -/
noncomputable def perm (x : List Bool) (hv : ValidPermutationTriple (icode x)) (k : Fin 3) :
    Equiv.Perm (Fin (rk x)) :=
  inputPermutation k (icode x) hv

/-- The values of the permutations are the entries. -/
theorem perm_apply_val {x : List Bool} (hv : ValidPermutationTriple (icode x)) (k : Fin 3)
    (i : Fin (rk x)) : (perm x hv k i).val = ent x k i.val := rfl

/-- `Schubert` at a valid input is the coefficient of its triple. -/
theorem schubert_eq_perm {x : List Bool} (hv : ValidPermutationTriple (icode x)) :
    schubert x = SchubertIntersections.schubertCoefficient (perm x hv 0) (perm x hv 1)
      (perm x hv 2) :=
  schubert_of_translated hv

/-- `Schubert` vanishes on invalid inputs. -/
theorem schubert_eq_zero {x : List Bool} (hv : ¬ ValidPermutationTriple (icode x)) :
    schubert x = 0 := by
  unfold schubert decodedCoefficient
  exact dite_eq_right hv

/-- A valid internal code comes from a valid input string. -/
theorem paperTripleValid_of_valid {x : List Bool} (hv : ValidPermutationTriple (icode x)) :
    PaperTripleValid x := by
  by_contra h
  rw [icode, paperTripleToInternal_of_invalid h] at hv
  exact not_validPermutationTriple_nil hv

/-- **A valid input is the input code of its triple.** -/
theorem eq_tripleCode {x : List Bool} (hv : ValidPermutationTriple (icode x)) :
    x = tripleCode (perm x hv 0) (perm x hv 1) (perm x hv 2) := by
  obtain ⟨rank, first, second, third, -, h1, h2, h3, hb, hcode, -⟩ :=
    (paperTripleValid_iff x).1 (paperTripleValid_of_valid hv)
  have hb' : ∀ value ∈ first ++ second ++ third, value ≤ rank := fun v hv' => (hb v hv').2
  have hic : icode x = encodeTriple (first.map fun value => value - 1)
      (second.map fun value => value - 1) (third.map fun value => value - 1) := by
    rw [icode, paperTripleToInternal_of_valid (paperTripleValid_of_valid hv), hcode,
      paperTripleCandidate_permutationCode rank first second third h1 h2 h3 hb']
  have hrk : rk x = rank := by
    rw [rk, inputDimension, hic, tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
    simp [listOf, h1]
  have hlist : ∀ (k : Fin 3) (l : List ℕ), l.length = rank →
      (∀ value ∈ l, 0 < value ∧ value ≤ rank) →
      listOf (first.map fun value => value - 1) (second.map fun value => value - 1)
        (third.map fun value => value - 1) k = l.map (fun value => value - 1) →
      oneLine (perm x hv k) = l := by
    intro k l hl hbl hk
    apply List.ext_getElem (by rw [oneLine, List.length_ofFn, hrk, hl])
    intro i hi1 hi2
    have hi : i < rank := hl ▸ hi2
    have hent : ent x k i = l[i] - 1 := by
      rw [ent, hic, boundedTripleEntry_encodeTriple _ _ _ _ k.isLt, hk]
      have hli := hbl _ (List.getElem_mem hi2)
      rw [List.getD_eq_getElem _ _ (by simpa using hi2), List.getElem_map]
      omega
    have hli := hbl _ (List.getElem_mem hi2)
    simp only [oneLine, List.getElem_ofFn]
    rw [perm_apply_val, hent]
    omega
  rw [tripleCode, hlist 0 first h1 (fun v h => hb v (by simp [h])) rfl,
    hlist 1 second h2 (fun v h => hb v (by simp [h])) rfl,
    hlist 2 third h3 (fun v h => hb v (by simp [h])) rfl, hrk, hcode]

/-- **The inversion counts are the lengths.** -/
theorem invCount_eq_length {x : List Bool} (hv : ValidPermutationTriple (icode x)) (k : Fin 3) :
    invCount x k = (permutationCoxeterSystem (rk x)).length (perm x hv k) := by
  rw [Counting.coxeterLength_eq_finLength, invCount, naturalInversionCount_eq_card,
    Schubert.FinPermutation.length, Schubert.FinPermutation.inversionSet]
  congr 1

/-- The prefix counts are the prefix ranks of the permutations. -/
theorem prefixRank_perm {x : List Bool} (hv : ValidPermutationTriple (icode x)) (k : Fin 3)
    (p q : Fin (rk x + 1)) :
    prefixRank (perm x hv k) p q = prefixCount x k p q := by
  rw [prefixRank, prefixCount, ← card_filter_fin (Nat.lt_succ_iff.1 p.isLt)]
  rfl

/-- **The rank criterion** (§2.1): the test of the verifier is Bruhat order. -/
theorem bruhatTest_iff {x : List Bool} (hv : ValidPermutationTriple (icode x)) (k : Fin 3) :
    BruhatTest x k ↔ (permutationCoxeterSystem (rk x)).BruhatLE (perm x hv k) (perm x hv 2) := by
  rw [permutation_bruhat_iff_ranks]
  constructor
  · intro h p q
    rw [prefixRank_perm, prefixRank_perm]
    exact h p p.isLt q q.isLt
  · intro h p hp q hq
    have := h ⟨p, hp⟩ ⟨q, hq⟩
    rwa [prefixRank_perm, prefixRank_perm] at this

/-- `N = n(n+1)/2` is the number of lower positions. -/
theorem numPos_eq (x : List Bool) : numPos x = numLower (rk x) := by
  have h : numLower (rk x) = rk x * (rk x + 1) / 2 :=
    (Fintype.card_congr (Equiv.refl _)).trans (card_lowerIdx (rk x))
  rw [numPos, h]

end Counting
