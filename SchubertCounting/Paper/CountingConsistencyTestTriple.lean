module

public import SchubertCounting.Paper.CountingMembershipGood
public import SchubertCounting.Encodings.PermutationCodeCorrectness

/-!
# Reading the triple of an input of Theorem 6.16

The code `tripleCode u v w` of §6.4 of a triple of permutations of `{1, …, n}`, `n ≥ 1`, is a
valid input of the verifier of §6.4: its rank is `n` and its permutations are `u`, `v`, `w`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich BruhatIntervals.TypeA

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

/-- The internal code of `tripleCode u v w`. -/
theorem icode_tripleCode (hn : 0 < n) :
    icode (tripleCode u v w) = encodeTriple (List.ofFn fun i => (u i).val)
      (List.ofFn fun i => (v i).val) (List.ofFn fun i => (w i).val) :=
  paperTripleToInternal_permutationCode hn ![u, v, w]

/-- `tripleCode u v w` is a valid triple. -/
theorem valid_tripleCode (hn : 0 < n) : ValidPermutationTriple (icode (tripleCode u v w)) := by
  rw [icode_tripleCode u v w hn]
  exact validPermutationTriple_encodeTriple_ofFn ![u, v, w]

/-- The rank read from `tripleCode u v w` is `n`. -/
theorem rk_tripleCode (hn : 0 < n) : rk (tripleCode u v w) = n := by
  rw [rk, inputDimension, icode_tripleCode u v w hn,
    tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
  simp [listOf]

/-- The permutations read are `u`, `v`, `w`. -/
theorem perm_tripleCode (hn : 0 < n) (k : Fin 3) (i : Fin (rk (tripleCode u v w))) :
    (perm (tripleCode u v w) (valid_tripleCode u v w hn) k i).val =
      (![u, v, w] k (Fin.cast (rk_tripleCode u v w hn) i)).val := by
  rw [perm_apply_val, ent]
  refine (congrArg (fun m => boundedTripleEntry m k.val i.val (icode (tripleCode u v w)))
    (rk_tripleCode u v w hn)).trans ?_
  rw [icode_tripleCode u v w hn]
  exact boundedTripleEntry_encodeTriple_ofFn (fun k => ⇑(![u, v, w] k)) k
    (Fin.cast (rk_tripleCode u v w hn) i)

end Counting
