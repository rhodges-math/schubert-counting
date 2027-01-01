module

public import SchubertCounting.ReductiveGroups.GLn.RootCoordinates
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootDecomposition
import all TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace

/-!
# The coordinate roots of a general linear group

The roots defined by the reductive-group tangent construction are indexed by ordered
pairs of distinct coordinate labels. Their positive roots have increasing coordinate labels.
-/

@[expose] public section

namespace ReductiveGroups.GLn

noncomputable section

open TauCeti.GeneralLinear

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)

/-- Ordered distinct coordinate pairs are exactly the roots of the general linear group. -/
def matrixRootEquiv : {p : Fin n × Fin n // p.1 ≠ p.2} ≃ (groupData K n).rootIndex :=
  Equiv.ofBijective (fun p => matrixRoot n p.val.1 p.val.2 p.property) ⟨by
    intro p q hpq
    have hchar := congrArg (groupData K n).rootCharacter hpq
    rw [rootCharacter_matrixRoot, rootCharacter_matrixRoot] at hchar
    have hpairs := (matrixUnitWeight_eq_matrixUnitWeight_iff p.property q.val.1 q.val.2).mp
      hchar.symm
    exact Subtype.ext (Prod.ext hpairs.1.symm hpairs.2.symm), by
      intro r
      obtain ⟨i, j, hij, hr⟩ := rootCharacter_pair n r
      refine ⟨⟨(i, j), hij⟩, ?_⟩
      apply (groupData K n).rootCharacter_injective
      exact (rootCharacter_matrixRoot n i j hij).trans hr.symm⟩

/-- The coordinate-pair equivalence is the matrix-root constructor. -/
theorem matrixRootEquiv_apply (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    matrixRootEquiv K n p = matrixRoot n p.val.1 p.val.2 p.property :=
  rfl

/-- Positivity of a root is the increasing order on its coordinate pair. -/
theorem matrixRootEquiv_positive (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    (groupData K n).rootBase.IsPos (matrixRootEquiv K n p) ↔ p.val.1 < p.val.2 :=
  matrixRoot_positive n p.val.1 p.val.2 p.property

/-- A coordinate difference as a vector of the integral root lattice, zero on the diagonal. -/
def matrixRootVector (a b : Fin n) : (groupData K n).rootSystem.rootSpan ℤ :=
  if h : a = b then 0 else
    (groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n a b h)

/-- The character of the coordinate difference is the corresponding coordinate vector. -/
theorem matrixRootVector_character (a b : Fin n) :
    (groupData K n).rootCharacterMap (matrixRootVector K n a b) =
      Finsupp.single (ULift.up a) (1 : ℤ) - Finsupp.single (ULift.up b) 1 := by
  classical
  by_cases hab : a = b
  · subst b
    simp only [matrixRootVector, dite_true, map_zero]
    exact (sub_self _).symm
  · simp only [matrixRootVector, dite_eq_right hab,
      (groupData K n).rootCharacterMap_root, rootCharacter_matrixRoot]
    rfl

/-- Coordinate differences in the root lattice satisfy their usual difference identity. -/
theorem matrixRootVector_sub (a b i : Fin n) :
    matrixRootVector K n a b = matrixRootVector K n a i - matrixRootVector K n b i := by
  apply (groupData K n).rootCharacterMap_injective
  rw [map_sub, matrixRootVector_character, matrixRootVector_character, matrixRootVector_character]
  abel

/-- Consecutive coordinate differences add as roots whenever their endpoints are distinct. -/
theorem matrixRoot_add (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (groupData K n).rootSystem.root (matrixRoot n a c hac) =
      (groupData K n).rootSystem.root (matrixRoot n a b hab) +
        (groupData K n).rootSystem.root (matrixRoot n b c hbc) := by
  have hspan : (groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n a c hac) =
      (groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n a b hab) +
        (groupData K n).rootSystem.rootSpanMem ℤ (matrixRoot n b c hbc) := by
    apply (groupData K n).rootCharacterMap_injective
    simp only [map_add, (groupData K n).rootCharacterMap_root, rootCharacter_matrixRoot]
    change Finsupp.single (ULift.up a) (1 : ℤ) - Finsupp.single (ULift.up c) 1 =
      (Finsupp.single (ULift.up a) (1 : ℤ) - Finsupp.single (ULift.up b) 1) +
        (Finsupp.single (ULift.up b) (1 : ℤ) - Finsupp.single (ULift.up c) 1)
    abel
  exact congrArg Subtype.val hspan

/-- The character-lattice image of a root reflection is its integral reflection formula. -/
theorem rootCharacter_reflection (r s : (groupData K n).rootIndex) :
    ((groupData K n).rootCharacter ((groupData K n).rootSystem.reflectionPerm r s)).toAdd =
      ((groupData K n).rootCharacter s).toAdd -
        ((groupData K n).rootSystem.pairingIn ℤ s r) • ((groupData K n).rootCharacter r).toAdd := by
  let G := groupData K n
  have href : G.rootSystem.rootSpanMem ℤ (G.rootSystem.reflectionPerm r s) =
      G.rootSystem.rootSpanMem ℤ s - (G.rootSystem.pairingIn ℤ s r) •
        G.rootSystem.rootSpanMem ℤ r := by
    apply Subtype.ext
    exact (G.rootSystem.root_reflectionPerm r s).trans
      (G.rootSystem.reflection_apply_root' ℤ)
  have h := congrArg G.rootCharacterMap href
  simpa only [map_sub, map_smul, G.rootCharacterMap_root] using h

end

end ReductiveGroups.GLn
