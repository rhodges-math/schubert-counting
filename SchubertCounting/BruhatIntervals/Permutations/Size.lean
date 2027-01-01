module

public import SchubertCounting.BruhatIntervals.Permutations.Realization
public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
import all TauCeti.GroupTheory.Coxeter.Bruhat.Basic

/-! # Coxeter systems indexed by permutation size

The rank-indexed type-A system on `Fin (n + 1)` also gives a size-indexed system on `Fin n`.
The empty permutation group is trivial and has no simple generators. In positive size, the
system is definitionally the existing type-A system of rank one less than the size.

## Main definitions

* `TypeA.permutationCoxeterSystem`: the adjacent-transposition system on `Equiv.Perm (Fin n)`.
-/

@[expose] public section

noncomputable section

namespace BruhatIntervals.TypeA

/-- The permutation groups of one entry and of no entries are isomorphic, both being trivial. -/
def emptyPermutationEquiv : Equiv.Perm (Fin 1) ≃* Equiv.Perm (Fin 0) where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := rfl

/-- The type-A Coxeter system on permutations of `n` entries, with `n - 1` simple generators. -/
def permutationCoxeterSystem : (n : ℕ) →
    CoxeterSystem (CoxeterMatrix.A (n - 1)) (Equiv.Perm (Fin n))
  | 0 => (coxeterSystem 0).map emptyPermutationEquiv
  | n + 1 => coxeterSystem n

/-- The positive-size simple generators are the original adjacent transpositions. -/
theorem permutationCoxeterSystem_simple (n : ℕ) (i : Fin n) :
    (permutationCoxeterSystem (n + 1)).simple i = Equiv.swap i.castSucc i.succ :=
  coxeterSystem_simple n i

/-- The empty permutation group has a single Bruhat interval. -/
theorem permutationCoxeterSystem_bruhatLE_zero (u v : Equiv.Perm (Fin 0)) :
    (permutationCoxeterSystem 0).BruhatLE u v := by
  have huv : u = v := Subsingleton.elim _ _
  subst v
  exact .refl

end BruhatIntervals.TypeA
