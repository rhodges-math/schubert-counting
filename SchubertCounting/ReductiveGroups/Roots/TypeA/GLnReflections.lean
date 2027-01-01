module

public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnRoots
public import SchubertCounting.ReductiveGroups.ForMathlib.CoordinateReflection
import all TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace

/-!
# Coordinate values of general-linear root reflections

The coroot functional is read on integral coordinate differences. Since reflection sends
roots to roots, their character coordinates stay between minus one and one.
Those bounds determine the coordinate transposition formula.
-/

@[expose] public section

namespace ReductiveGroups.GLn

noncomputable section

open TauCeti.GeneralLinear

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)

private def pairingCoord (i : Fin n) (r : (groupData K n).rootIndex) (a : Fin n) : ℤ :=
  (groupData K n).rootSystem.coroot'In ℤ r (matrixRootVector K n a i)

private theorem pairingCoord_sub (i : Fin n) (r : (groupData K n).rootIndex) (a b : Fin n) :
    (groupData K n).rootSystem.coroot'In ℤ r (matrixRootVector K n a b) =
      pairingCoord K n i r a - pairingCoord K n i r b := by
  rw [matrixRootVector_sub K n a b i, map_sub]
  rfl

private theorem pairingCoord_root (i : Fin n) (r : (groupData K n).rootIndex)
    (a b : Fin n) (hab : a ≠ b) :
    (groupData K n).rootSystem.pairingIn ℤ (matrixRoot n a b hab) r =
      pairingCoord K n i r a - pairingCoord K n i r b := by
  simpa only [matrixRootVector, dite_eq_right hab,
    RootPairing.coroot'In_rootSpanMem_eq_pairingIn] using pairingCoord_sub K n i r a b

private theorem reflection_coordinate_bound (i j : Fin n) (hij : i ≠ j)
    (a b : Fin n) (hab : a ≠ b) (k : Fin n) :
    let c := pairingCoord K n i (matrixRoot n i j hij)
    let value : ℤ := (if k = a then 1 else 0) - (if k = b then 1 else 0) -
      (c a - c b) * ((if k = i then 1 else 0) - (if k = j then 1 else 0));
    -1 ≤ value ∧ value ≤ 1 := by
  let G := groupData K n
  let r : G.rootIndex := matrixRoot n i j hij
  let s : G.rootIndex := matrixRoot n a b hab
  let reflected := G.rootSystem.reflectionPerm r s
  obtain ⟨x, y, _, hxy⟩ := rootCharacter_pair n reflected
  have h := rootCharacter_reflection K n r s
  have hcoord := congrArg (fun f : G.torusIndex →₀ ℤ => f (ULift.up k)) h
  have hr : G.rootCharacter r = matrixUnitWeight i j := rootCharacter_matrixRoot n i j hij
  have hs : G.rootCharacter s = matrixUnitWeight a b := rootCharacter_matrixRoot n a b hab
  change ((G.rootCharacter reflected).toAdd (ULift.up k)) = _ at hcoord
  rw [hxy, hr, hs, pairingCoord_root K n i r a b hab] at hcoord
  change ((Finsupp.single (ULift.up x) (1 : ℤ) - Finsupp.single (ULift.up y) 1 :
      ULift.{u} (Fin n) →₀ ℤ)
      (ULift.up k)) =
    ((Finsupp.single (ULift.up a) (1 : ℤ) - Finsupp.single (ULift.up b) 1) -
      (pairingCoord K n i r a - pairingCoord K n i r b) •
        (Finsupp.single (ULift.up i) (1 : ℤ) - Finsupp.single (ULift.up j) 1) :
          ULift.{u} (Fin n) →₀ ℤ)
          (ULift.up k) at hcoord
  have hvalue : ((if k = x then 1 else 0) - (if k = y then 1 else 0) : ℤ) =
      (if k = a then 1 else 0) - (if k = b then 1 else 0) -
        (pairingCoord K n i r a - pairingCoord K n i r b) *
          ((if k = i then 1 else 0) - (if k = j then 1 else 0)) := by
    simpa only [
      sub_apply, smul_apply, Finsupp.single_apply,
      smul_eq_mul, ULift.ext_iff, eq_comm] using hcoord
  change -1 ≤ (if k = a then 1 else 0) - (if k = b then 1 else 0) -
      (pairingCoord K n i r a - pairingCoord K n i r b) *
        ((if k = i then 1 else 0) - (if k = j then 1 else 0)) ∧ _
  rw [← hvalue]
  split_ifs <;> omega

/-- The integral root-coroot pairing is the coordinate-difference Cartan formula. -/
theorem matrixRoot_pairing (i j : Fin n) (hij : i ≠ j) (a b : Fin n) (hab : a ≠ b) :
    (groupData K n).rootSystem.pairingIn ℤ (matrixRoot n a b hab) (matrixRoot n i j hij) =
      ((if a = i then 1 else 0) - (if a = j then 1 else 0)) -
        ((if b = i then 1 else 0) - (if b = j then 1 else 0)) := by
  let r : (groupData K n).rootIndex := matrixRoot n i j hij
  let c := pairingCoord K n i r
  have hself : c i - c j = 2 := by
    rw [← pairingCoord_root K n i r i j hij]
    exact (groupData K n).rootSystem.pairingIn_same ℤ r
  have hbound := reflection_coordinate_bound K n i j hij
  have hcoeff := Function.coordinate_reflection_coeff c i j hij hself hbound a b
  exact (pairingCoord_root K n i r a b hab).trans hcoeff

/-- Reflecting a matrix root transposes the corresponding two coordinate labels. -/
theorem matrixRoot_reflection (i j : Fin n) (hij : i ≠ j) (a b : Fin n) (hab : a ≠ b) :
    (groupData K n).rootSystem.reflectionPerm (matrixRoot n i j hij) (matrixRoot n a b hab) =
      matrixRoot n (Equiv.swap i j a) (Equiv.swap i j b)
        (fun h => hab ((Equiv.swap i j).injective h)) := by
  let G := groupData K n
  apply G.rootCharacter_injective
  rw [rootCharacter_matrixRoot]
  apply Multiplicative.toAdd.injective
  rw [rootCharacter_reflection, rootCharacter_matrixRoot, rootCharacter_matrixRoot,
    matrixRoot_pairing]
  change (Finsupp.single (ULift.up a) (1 : ℤ) - Finsupp.single (ULift.up b) 1) -
      (((if a = i then (1 : ℤ) else 0) - (if a = j then 1 else 0)) -
        ((if b = i then 1 else 0) - (if b = j then 1 else 0))) •
      (Finsupp.single (ULift.up i) (1 : ℤ) - Finsupp.single (ULift.up j) 1) =
    Finsupp.single (ULift.up (Equiv.swap i j a)) (1 : ℤ) -
      Finsupp.single (ULift.up (Equiv.swap i j b)) 1
  ext k
  have h := Function.coordinate_swap_difference i j hij a b k.down
  simpa only [
    sub_apply, smul_apply, Finsupp.single_apply,
    smul_eq_mul, ULift.ext_iff, eq_comm] using h

end

end ReductiveGroups.GLn
