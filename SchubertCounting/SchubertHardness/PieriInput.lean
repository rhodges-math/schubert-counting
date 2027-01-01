module

public import SchubertCounting.SchubertHardness.RestrictedSchubert
public import SchubertCounting.FlagVarieties.TypeA.Permutations.ColumnPieri
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Single-cycle Pieri inputs

The second permutation is a product of separated increasing adjacent pairs. The relative
target has one nontrivial cycle, whose length is one more than the inversion-length increase.
-/

@[expose] public section

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation

/-- The increasing adjacent pair at a zero-based starting position. -/
def pieriPairFactor {n : ℕ} (start : Fin (n - 2)) : Equiv.Perm (Fin n) :=
  columnPieriFactor ⟨start.val + 1, by have := start.isLt; omega⟩

/-- A product of increasing adjacent pairs whose starting positions are separated by three. -/
def IsSeparatedPieriProduct {n : ℕ} (v : Equiv.Perm (Fin n)) : Prop :=
  ∃ starts : List (Fin (n - 2)),
    starts.Pairwise (fun i j => i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) ∧
      v = (starts.map pieriPairFactor).prod

/-- A separated column product with a single relative cycle of the prescribed length. -/
def IsSingleCyclePieri {n : ℕ} (u v w : Equiv.Perm (Fin n)) : Prop :=
  IsSeparatedPieriProduct v ∧ (u⁻¹ * w).IsCycle ∧
    (u⁻¹ * w).supportFinset.card = length w - length u + 1

/-- A valid binary permutation triple satisfying the single-cycle Pieri conditions. -/
def SingleCyclePieriCode (code : List Bool) : Prop :=
  ∃ valid : PaperTripleValid code,
    let z := paperTripleToInternal code
    let h := validPermutationTriple_translation valid
    IsSingleCyclePieri
      (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)

end Sandwich
