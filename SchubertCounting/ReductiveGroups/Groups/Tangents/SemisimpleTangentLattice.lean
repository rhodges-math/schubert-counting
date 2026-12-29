import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.Subgroup.Saturated
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Semisimple Tangent Lattice

The integral relations among eigenvalues of a diagonal tangent matrix.
Their quotient lattice has no torsion in characteristic zero. -/

noncomputable section
namespace ReductiveGroups

universe u
variable {K ι : Type u} [Field K] [CharZero K]

/-- Additive weight of a Laurent monomial under the diagonal derivation
whose eigenvalues are `eigenvalue`. -/
def diagonalTangentWeight (eigenvalue : ι → K) : (ι →₀ ℤ) →+ K :=
  (Finsupp.linearCombination ℤ eigenvalue).toAddMonoidHom

omit [CharZero K] in
/-- The equality is

```lean
diagonalTangentWeight eigenvalue (Finsupp.single i z) = z • eigenvalue i
```
-/
@[simp] theorem diagonalTangentWeight_single (eigenvalue : ι → K) (i : ι) (z : ℤ) :
    diagonalTangentWeight eigenvalue (Finsupp.single i z) = z • eigenvalue i := by
  simp [diagonalTangentWeight]

/-- Every homomorphism from a character group to a torsion-free group kills
the character group's torsion. -/
theorem torsion_le_ker_of_torsionFree
    {M N : Type*} [CommGroup M] [CommGroup N] [IsMulTorsionFree N]
    (f : M →* N) : CommGroup.torsion M ≤ f.ker := by
  intro m hm
  have hm' : f m ∈ CommGroup.torsion N := (CommGroup.le_comap_torsion f) hm
  rw [CommGroup.isMulTorsionFree_iff_torsion_eq_bot.mp inferInstance] at hm'
  simpa using hm'

/-- Universal factorization of a character homomorphism through the
torsion-free quotient. -/
def torsionFreeFactor
    {M N : Type*} [CommGroup M] [CommGroup N] [IsMulTorsionFree N]
    (f : M →* N) : (M ⧸ CommGroup.torsion M) →* N :=
  QuotientGroup.lift (CommGroup.torsion M) f (torsion_le_ker_of_torsionFree f)

/-- The equality is

```lean
torsionFreeFactor f (QuotientGroup.mk m) = f m
```
-/
@[simp] theorem torsionFreeFactor_mk
    {M N : Type*} [CommGroup M] [CommGroup N] [IsMulTorsionFree N]
    (f : M →* N) (m : M) :
    torsionFreeFactor f (QuotientGroup.mk m) = f m := by
  rfl

/-- A finitely generated character group modulo torsion is (noncanonically)
the character lattice of a finite-rank split torus. -/
theorem TorsionFreeCharacterGroup.exists_finLattice
    (M : Type u) [CommGroup M] [Group.FG M] :
    ∃ r : ℕ, Nonempty
      ((M ⧸ CommGroup.torsion M) ≃* Multiplicative (Fin r →₀ ℤ)) := by
  have hfinite : Module.Finite ℤ (Additive (M ⧸ CommGroup.torsion M)) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  obtain ⟨r, b⟩ :=
    Module.basisOfFiniteTypeTorsionFree' (R := ℤ)
      (M := Additive (M ⧸ CommGroup.torsion M))
  exact ⟨r, ⟨(MulEquiv.multiplicativeAdditive
    (M ⧸ CommGroup.torsion M)).symm.trans
      (AddEquiv.toMultiplicative b.repr.toAddEquiv)⟩⟩

end ReductiveGroups
