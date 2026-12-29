import SchubertCounting.Paper.CountingCyclicRationalField
import Mathlib.FieldTheory.Fixed
import Mathlib.Data.ZMod.QuotientGroup

/-! # The fixed field of a cyclic permutation of rational indeterminates -/

namespace Counting

variable (k : Type*) [Field k] (m : ℕ)

local notation "K" => RationalVarField k (Fin (m + 1))
local notation "G" => Subgroup.zpowers (rationalRotation k m)

private instance rotationGroup_finite : Finite G :=
  finite_zpowers.mpr (orderOf_pos_iff.mp ((orderOf_rationalRotation k m).symm ▸ Nat.succ_pos m))

/-- The fixed field of the rotation of all rational indeterminates. -/
noncomputable abbrev RationalRotationFixed := FixedPoints.subfield G K

/-- The fixed field contains the original coefficient field. -/
theorem rationalRotationFixed_mem_const (x : k) :
    algebraMap k K x ∈ RationalRotationFixed k m := by
  change ∀ g : G, g • algebraMap k K x = algebraMap k K x
  intro g
  exact g.val.commutes x

/-- The rational function field has degree equal to the cycle length over its fixed field. -/
theorem rationalRotationFixed_degree : Module.finrank (RationalRotationFixed k m) K = m + 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_zpowers, orderOf_rationalRotation]

private noncomputable def rotationGenerator : G := ⟨rationalRotation k m, Subgroup.mem_zpowers _⟩

/-- The rational rotation as an automorphism over its fixed field. -/
noncomputable def rationalFixedRotation : K ≃ₐ[RationalRotationFixed k m] K :=
  FixedPoints.toAlgAutMulEquiv G K (rotationGenerator k m)

/-- Extending the fixed scalars leaves the action on the rational function field unchanged. -/
theorem rationalFixedRotation_apply (x : K) :
    rationalFixedRotation k m x = rationalRotation k m x := rfl

/-- The automorphism over the fixed field has the same cyclic order. -/
theorem orderOf_rationalFixedRotation : orderOf (rationalFixedRotation k m) = m + 1 := by
  rw [rationalFixedRotation, MulEquiv.orderOf_eq]
  exact (orderOf_injective (Subgroup.subtype G) Subtype.coe_injective
    (rotationGenerator k m)).symm.trans (orderOf_rationalRotation k m)

end Counting
