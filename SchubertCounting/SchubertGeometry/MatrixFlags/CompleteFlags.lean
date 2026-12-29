import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Preorder.Finite

/-!
# Indexed complete flags

A complete flag is indexed by the dimensions of its subspaces. Its range is a maximal chain
of submodules, and taking that range is injective.

## Main definitions

* `SchubertGeometry.MatrixFlags.CompleteFlag`: an indexed complete flag in coordinate space.
* `SchubertGeometry.MatrixFlags.CompleteFlag.ofBasis`: the flag of initial basis spans.
* `SchubertGeometry.MatrixFlags.CompleteFlag.toFlag`: the associated maximal chain.

## Main results

* `SchubertGeometry.MatrixFlags.CompleteFlag.step_finrank`: step dimensions equal their indices.

## Implementation notes

The steps are indexed from zero through the ambient dimension, including both endpoints.
-/

namespace SchubertGeometry.MatrixFlags

/-- A complete flag in coordinate space is a chain from zero to the whole space with
one-dimensional successive intervals. -/
structure CompleteFlag (K : Type*) [DivisionRing K] (n : ℕ) where
  /-- The subspace at each rank. -/
  step : Fin (n + 1) → Submodule K (Fin n → K)
  /-- The rank-zero member is zero. -/
  step_zero : step 0 = ⊥
  /-- The rank-`n` member is the whole space. -/
  step_last : step (Fin.last n) = ⊤
  /-- Consecutive subspaces form a cover in the subspace lattice. -/
  step_covBy : ∀ i : Fin n, step i.castSucc ⋖ step i.succ

namespace CompleteFlag

variable {K : Type*} [DivisionRing K] {n : ℕ}

/-- Complete flags are equal when their indexed subspaces are equal. -/
@[ext] theorem ext {F H : CompleteFlag K n} (h : ∀ j, F.step j = H.step j) : F = H := by
  cases F
  cases H
  congr
  exact funext h

/-- Consecutive members of a complete flag are nested. -/
theorem step_castSucc_le_step_succ (F : CompleteFlag K n) (i : Fin n) :
    F.step i.castSucc ≤ F.step i.succ :=
  (F.step_covBy i).le

/-- The subspaces of a complete flag are strictly increasing. -/
theorem step_strictMono (F : CompleteFlag K n) : StrictMono F.step :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (F.step_covBy i).lt

/-- The dimension of each step equals its index. -/
theorem step_finrank (F : CompleteFlag K n) (j : Fin (n + 1)) :
    Module.finrank K (F.step j) = j.val := by
  let rankIndex : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨Module.finrank K (F.step i), Nat.lt_succ_of_le (by
      simpa only [Module.finrank_pi, Fintype.card_fin] using (F.step i).finrank_le)⟩
  have hstrict : StrictMono rankIndex := fun _ _ hij =>
    Submodule.finrank_lt_finrank_of_lt (F.step_strictMono hij)
  exact congrArg Fin.val (hstrict.apply_eq (x := j))

/-- An ordered basis determines the complete flag of its initial spans. -/
def ofBasis (b : Module.Basis (Fin n) K (Fin n → K)) : CompleteFlag K n where
  step := b.flag
  step_zero := b.flag_zero
  step_last := b.flag_last
  step_covBy := b.flag_covBy

/-- A basis flag has the initial basis span as its step. -/
theorem ofBasis_step (b : Module.Basis (Fin n) K (Fin n → K)) (j : Fin (n + 1)) :
    (ofBasis b).step j = b.flag j :=
  rfl

/-- The standard flag consists of the initial coordinate subspaces. -/
noncomputable def standardFlag : CompleteFlag K n :=
  ofBasis (Pi.basisFun K (Fin n))

/-- A permutation flag orders the coordinate basis by the permutation values. -/
noncomputable def permutationFlag (v : Equiv.Perm (Fin n)) : CompleteFlag K n :=
  ofBasis ((Pi.basisFun K (Fin n)).reindex v.symm)

/-- The range of an indexed complete flag is a maximal chain of subspaces. -/
def toFlag (F : CompleteFlag K n) : Flag (Submodule K (Fin n → K)) :=
  Flag.rangeFin F.step F.step_zero F.step_last (fun i => (F.step_covBy i).wcovBy)

/-- Membership in the associated maximal chain means equality with an indexed step. -/
theorem mem_toFlag (F : CompleteFlag K n) (U : Submodule K (Fin n → K)) :
    U ∈ F.toFlag ↔ ∃ j : Fin (n + 1), F.step j = U :=
  Iff.rfl

end CompleteFlag

end SchubertGeometry.MatrixFlags
