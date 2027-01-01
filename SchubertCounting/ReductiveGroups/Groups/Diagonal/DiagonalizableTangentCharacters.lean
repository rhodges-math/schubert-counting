module

public import SchubertCounting.ReductiveGroups.Groups.Tangents.CharacterDifferential
public import TauCeti.RingTheory.Derivation.DualNumber
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.Data.Finsupp.Ext
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Algebra.Lie.AdjointAction.Basic
import all TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

/-!
# Diagonalizable Tangent Characters

Tangent vectors separating characters of a diagonalizable group. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open TrivSqZeroExt

variable {K M : Type*} [Field K] [CommGroup M]

/-- The dual-number character `m ↦ 1 + ψ(m) ε` attached to an additive functional `ψ`
on the character group. -/
def dualCharacter (ψ : M →* Multiplicative K) : M →* DualNumber K where
  toFun m := inl 1 + inr (ψ m).toAdd
  map_one' := by
    ext <;> simp
  map_mul' a b := by
    ext <;> simp [fst_mul, snd_mul, map_mul, add_comm]

/-- The dual-number-valued point of `K[M]` obtained by extending `dualCharacter ψ`
linearly. -/
def dualCharacterAlgHom (ψ : M →* Multiplicative K) :
    MonoidAlgebra K M →ₐ[K] DualNumber K :=
  MonoidAlgebra.lift K (DualNumber K) M (dualCharacter ψ)

/-- The dual-number point `dualCharacterAlgHom ψ` lies over the identity: its first
component is the counit of `K[M]`. -/
theorem dualCharacterAlgHom_fst (ψ : M →* Multiplicative K) :
    (fstHom K K K).comp (dualCharacterAlgHom ψ) =
      Bialgebra.counitAlgHom K (MonoidAlgebra K M) := by
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [dualCharacterAlgHom, dualCharacter]
  · ext

/-- A tangent vector obtained by lifting an additive functional on
the character group to a dual-number-valued point. -/
def diagonalizableTangentOfAdditive (ψ : M →* Multiplicative K) :
    Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K) := by
  let φ : MonoidAlgebra K M →ₐ[K] DualNumber K := dualCharacterAlgHom ψ
  have hφ : (fstHom K K K).comp φ =
      Bialgebra.counitAlgHom K (MonoidAlgebra K M) :=
    dualCharacterAlgHom_fst ψ
  exact (TauCeti.derivationToTrivSqZeroExtEquivLift K (MonoidAlgebra K M)
    (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K)
    (M := TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K)).symm ⟨φ, hφ⟩

/-- The equality is

```lean
characterDifferential (K := K) m (diagonalizableTangentOfAdditive ψ) =
      (ψ m).toAdd
```
-/
theorem CharacterDifferential.of_additive_tangent
    (ψ : M →* Multiplicative K) (m : M) :
    characterDifferential (K := K) m (diagonalizableTangentOfAdditive ψ) =
      (ψ m).toAdd := by
  change (diagonalizableTangentOfAdditive ψ)
    (MonoidAlgebra.single m 1) = (ψ m).toAdd
  unfold diagonalizableTangentOfAdditive
  rw [TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply]
  change snd (dualCharacterAlgHom ψ (MonoidAlgebra.single m 1)) = _
  rw [dualCharacterAlgHom, MonoidAlgebra.lift_single, one_smul]
  change snd (inl 1 + inr (ψ m).toAdd) = _
  simp

/-- A tangent vector gives an additive character functional,
written as a multiplicative homomorphism into the additively tagged field. -/
def diagonalizableTangentCharacter
    (d : Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K)) :
    M →* Multiplicative K where
  toFun m := Multiplicative.ofAdd (characterDifferential m d)
  map_one' := by simp
  map_mul' a b := by
    change Multiplicative.ofAdd (characterDifferential (a * b) d) =
      Multiplicative.ofAdd (characterDifferential a d + characterDifferential b d)
    rw [characterDifferential_mul]
    rfl

/-- The equality is

```lean
(diagonalizableTangentCharacter d m).toAdd = characterDifferential m d
```
-/
@[simp] theorem diagonalizableTangentCharacter_apply
    (d : Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K)) (m : M) :
    (diagonalizableTangentCharacter d m).toAdd = characterDifferential m d := rfl

/-- Derivations at the counit of a diagonalizable group are determined by
their values on its monomial characters. -/
theorem diagonalizableTangent_ext
    (d e : Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K))
    (h : ∀ m : M, characterDifferential m d = characterDifferential m e) : d = e := by
  apply Derivation.ext
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of m =>
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K
        (MonoidAlgebra K M) K).injective
      simpa only [MonoidAlgebra.of_apply, characterDifferential_apply] using h m
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | smul r x hx => simpa only [Derivation.map_smul] using congrArg (r • ·) hx

variable {ι : Type*}

/-- The additive functional selecting one integer lattice coordinate. -/
def latticeCoordinateCharacter (i : ι) :
    Multiplicative (ι →₀ ℤ) →* Multiplicative K where
  toFun m := Multiplicative.ofAdd ((m.toAdd i : ℤ) : K)
  map_one' := by simp
  map_mul' a b := by simp [Int.cast_add]

/-- A coordinate tangent vector evaluates a lattice character at that
coordinate, viewed in the field. -/
theorem characterDifferential_latticeCoordinate (i : ι)
    (α : Multiplicative (ι →₀ ℤ)) :
    characterDifferential (K := K) α
      (diagonalizableTangentOfAdditive (latticeCoordinateCharacter (K := K) i)) =
        ((α.toAdd i : ℤ) : K) := by
  exact CharacterDifferential.of_additive_tangent _ _

/-- Evaluation of a split-torus tangent vector on the individual lattice coordinates. -/
def latticeTangentCoordinates :
    Derivation K (MonoidAlgebra K (Multiplicative (ι →₀ ℤ)))
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K (Multiplicative (ι →₀ ℤ))) K) →ₗ[K]
      (ι → K) where
  toFun d i := characterDifferential (Multiplicative.ofAdd (Finsupp.single i 1)) d
  map_add' d e := by
    ext i
    exact (characterDifferential (Multiplicative.ofAdd (Finsupp.single i 1))).map_add d e
  map_smul' r d := by
    ext i
    exact (characterDifferential (Multiplicative.ofAdd (Finsupp.single i 1))).map_smul r d

/-- Values on the lattice-coordinate characters determine a split-torus tangent vector. -/
theorem latticeTangentCoordinates_injective :
    Function.Injective (latticeTangentCoordinates (K := K) (ι := ι)) := by
  intro d e hde
  let fd : (ι →₀ ℤ) →+ K := (diagonalizableTangentCharacter d).toAdditive
  let fe : (ι →₀ ℤ) →+ K := (diagonalizableTangentCharacter e).toAdditive
  have hfg : fd = fe := by
    apply Finsupp.addHom_ext
    intro i z
    have hi : fd (Finsupp.single i (1 : ℤ)) = fe (Finsupp.single i (1 : ℤ)) :=
      congrFun hde i
    calc
      _ = fd (z • Finsupp.single i (1 : ℤ)) := by simp
      _ = z • fd (Finsupp.single i (1 : ℤ)) := fd.map_zsmul z _
      _ = z • fe (Finsupp.single i (1 : ℤ)) := congrArg (fun r : K => z • r) hi
      _ = fe (z • Finsupp.single i (1 : ℤ)) := (fe.map_zsmul z _).symm
      _ = _ := by simp
  apply diagonalizableTangent_ext
  intro m
  exact DFunLike.congr_fun hfg m.toAdd

/-- Every coordinate velocity occurs as a split-torus tangent vector. -/
theorem latticeTangentCoordinates_surjective [Finite ι] :
    Function.Surjective (latticeTangentCoordinates (K := K) (ι := ι)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  intro v
  refine ⟨∑ i, v i • diagonalizableTangentOfAdditive (latticeCoordinateCharacter (K := K) i), ?_⟩
  ext j
  let χ := Multiplicative.ofAdd (Finsupp.single j (1 : ℤ))
  change characterDifferential χ
    (∑ i, v i • diagonalizableTangentOfAdditive (latticeCoordinateCharacter (K := K) i)) = v j
  calc
    _ = ∑ i, characterDifferential χ
        (v i • diagonalizableTangentOfAdditive (latticeCoordinateCharacter (K := K) i)) :=
      map_sum (characterDifferential χ) _ _
    _ = ∑ i, v i • characterDifferential χ
        (diagonalizableTangentOfAdditive (latticeCoordinateCharacter (K := K) i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (characterDifferential χ).map_smul _ _
    _ = ∑ i, v i • ((Finsupp.single j (1 : ℤ) i : ℤ) : K) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun x : K => v i • x)
        (characterDifferential_latticeCoordinate (K := K) i χ)
    _ = v j := by simp [Finsupp.single_apply]

/-- The tangent space of a split torus is the full space of its coordinate velocities. -/
def latticeTangentEquiv [Finite ι] :
    Derivation K (MonoidAlgebra K (Multiplicative (ι →₀ ℤ)))
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K (Multiplicative (ι →₀ ℤ))) K) ≃ₗ[K]
      (ι → K) :=
  LinearEquiv.ofBijective latticeTangentCoordinates
    ⟨latticeTangentCoordinates_injective, latticeTangentCoordinates_surjective⟩

/-- Split-torus coordinates give a tangent basis, including all central directions. -/
def latticeTangentBasis [Finite ι] :
    Module.Basis ι K
      (Derivation K (MonoidAlgebra K (Multiplicative (ι →₀ ℤ)))
        (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K (Multiplicative (ι →₀ ℤ))) K)) := by
  letI : Fintype ι := Fintype.ofFinite ι
  exact (Pi.basisFun K ι).map (latticeTangentEquiv (K := K) (ι := ι)).symm

/-- A nonidentity character of a free integer lattice has nonzero
differential at the identity in characteristic zero. -/
theorem characterDifferential_ne_zero_of_ne_one [CharZero K]
    (α : Multiplicative (ι →₀ ℤ)) (hα : α ≠ 1) :
    characterDifferential (K := K) α ≠ 0 := by
  have hne : α.toAdd ≠ 0 := by
    intro hz
    apply hα
    cases α with
    | ofAdd a =>
      change a = 0 at hz
      subst a
      rfl
  obtain ⟨i, hi⟩ : ∃ i, α.toAdd i ≠ 0 := by
    by_contra! hn
    apply hne
    ext i
    exact hn i
  intro hzero
  have hv := congrArg (fun f : Derivation K (MonoidAlgebra K
      (Multiplicative (ι →₀ ℤ)))
      (TauCeti.Bialgebra.CounitAlgebra K
        (MonoidAlgebra K (Multiplicative (ι →₀ ℤ))) K) →ₗ[K] K =>
      f (diagonalizableTangentOfAdditive (latticeCoordinateCharacter (K := K) i))) hzero
  rw [characterDifferential_latticeCoordinate, LinearMap.zero_apply] at hv
  exact (Int.cast_ne_zero.mpr hi) hv

end ReductiveGroups
