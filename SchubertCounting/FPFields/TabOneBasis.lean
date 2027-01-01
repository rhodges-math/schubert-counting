module

public import Mathlib.Data.ZMod.Basic
public import SchubertCounting.FPFields.TabBasis
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Logic.Equiv.Sigma

/-! # Putting the identity first in a binary field basis -/

@[expose] public section

namespace FPFields

open FPLinearAlgebra

private theorem binary_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Change coordinates after replacing a pivot basis vector by the identity. -/
def binaryUnitShear {n : ℕ} (p : Fin n) (c v : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
  if i = p then v p else v i + c i * v p

/-- The coordinate change `FPFields.binaryUnitShear` is an involution. -/
theorem binaryUnitShear_twice {n : ℕ} (p : Fin n) (c v : Fin n → ZMod 2) :
    binaryUnitShear p c (binaryUnitShear p c v) = v := by
  funext i
  by_cases hi : i = p
  · subst i
    simp [binaryUnitShear]
  · have hp : binaryUnitShear p c v p = v p := by simp [binaryUnitShear]
    rw [binaryUnitShear, ite_eq_right hi, hp, binaryUnitShear, ite_eq_right hi,
      add_assoc, binary_add_self, add_zero]

/-- The coordinate change `FPFields.binaryUnitShear` as a linear involution of `Fin n → ZMod 2`. -/
def binaryUnitShearEquiv {n : ℕ} (p : Fin n) (c : Fin n → ZMod 2) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Fin n → ZMod 2 where
  toFun := binaryUnitShear p c
  invFun := binaryUnitShear p c
  left_inv := binaryUnitShear_twice p c
  right_inv := binaryUnitShear_twice p c
  map_add' u v := by
    funext i
    by_cases hi : i = p
    · simp [binaryUnitShear, hi]
    · simp only [binaryUnitShear, ite_eq_right hi, Pi.add_apply]
      ring
  map_smul' a v := by
    funext i
    by_cases hi : i = p
    · simp [binaryUnitShear, hi]
    · simp only [binaryUnitShear, ite_eq_right hi, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      ring

variable {n : ℕ} {R : Type*} [Field R] [Algebra (ZMod 2) R]

/-- The basis of `R` whose coordinates are those of `b` changed by `FPFields.binaryUnitShear` at the
pivot `p`; it replaces `b p` by `1` when the `p`-th coordinate of `1` is one. -/
noncomputable def binaryUnitBasisAt (b : Module.Basis (Fin n) (ZMod 2) R) (p : Fin n) :
    Module.Basis (Fin n) (ZMod 2) R :=
  Module.Basis.ofEquivFun (b.equivFun.trans (binaryUnitShearEquiv p (b.equivFun 1)))

private theorem binaryUnitBasisAt_apply (b : Module.Basis (Fin n) (ZMod 2) R)
    (p : Fin n) (hp : b.repr 1 p = 1) (i : Fin n) :
    binaryUnitBasisAt b p i = if i = p then 1 else b i := by
  apply (binaryUnitBasisAt b p).equivFun.injective
  funext j
  rw [Module.Basis.equivFun_self]
  rw [show (binaryUnitBasisAt b p).equivFun =
      b.equivFun.trans (binaryUnitShearEquiv p (b.equivFun 1)) by
    rw [binaryUnitBasisAt, Module.Basis.equivFun_ofEquivFun]]
  change (if i = j then 1 else 0) = binaryUnitShear p (b.equivFun 1)
    (b.equivFun (if i = p then 1 else b i)) j
  by_cases hi : i = p
  · subst i
    by_cases hj : j = p
    · subst j
      simpa [binaryUnitShear, Module.Basis.equivFun_apply] using hp.symm
    · simp [binaryUnitShear, Module.Basis.equivFun_apply, hj, Ne.symm hj, hp, binary_add_self]
  · by_cases hj : j = p <;> simp [binaryUnitShear, hi, hj]

/-- Replace a pivot vector by the identity and move it to the first position. -/
noncomputable def binaryOneBasis (b : Module.Basis (Fin n) (ZMod 2) R) (p : Fin n)
    (hn : 0 < n) : Module.Basis (Fin n) (ZMod 2) R :=
  (binaryUnitBasisAt b p).reindex (Equiv.swap (⟨0, hn⟩ : Fin n) p)

/-- The identity-first basis: the identity in the first slot and the swapped vectors of `b`
elsewhere. -/
theorem binaryOneBasis_apply (b : Module.Basis (Fin n) (ZMod 2) R)
    (p : Fin n) (hn : 0 < n) (hp : b.repr 1 p = 1) (i : Fin n) :
    binaryOneBasis b p hn i =
      if i = ⟨0, hn⟩ then 1 else b (Equiv.swap (⟨0, hn⟩ : Fin n) p i) := by
  let e := Equiv.swap (⟨0, hn⟩ : Fin n) p
  change (binaryUnitBasisAt b p).reindex e i = _
  rw [Module.Basis.reindex_apply]
  have he : e.symm = e := rfl
  rw [he, binaryUnitBasisAt_apply b p hp]
  have hz : e ⟨0, hn⟩ = p := Equiv.swap_apply_left _ _
  by_cases hi : i = ⟨0, hn⟩
  · subst i
    rw [hz, ite_eq_left rfl, ite_eq_left rfl]
  · have hne : e i ≠ p := fun h => hi (e.injective (h.trans hz.symm))
    rw [ite_eq_right hne, ite_eq_right hi]

/-- The first vector of the identity-first basis is the identity. -/
theorem binaryOneBasis_zero (b : Module.Basis (Fin n) (ZMod 2) R)
    (p : Fin n) (hn : 0 < n) (hp : b.repr 1 p = 1) : bv (binaryOneBasis b p hn) 0 = 1 := by
  rw [bv, dite_eq_left hn, binaryOneBasis_apply b p hn hp, ite_eq_left rfl]

/-- Coordinates in the identity-first basis, by the shear of the coordinates in `b`. -/
theorem binaryOneBasis_repr (b : Module.Basis (Fin n) (ZMod 2) R)
    (p : Fin n) (hn : 0 < n) (x : R) (i : Fin n) :
    (binaryOneBasis b p hn).repr x i =
      binaryUnitShear p (b.equivFun 1) (b.equivFun x) (Equiv.swap (⟨0, hn⟩ : Fin n) p i) := by
  rw [binaryOneBasis, Module.Basis.repr_reindex_apply,
    binaryUnitBasisAt, Module.Basis.ofEquivFun_repr_apply]
  rfl

end FPFields
