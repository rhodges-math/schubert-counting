module

public import SchubertCounting.Paper.CountingCyclicFixedField
public import SchubertCounting.Paper.CountingCyclicSplitBasis

/-! # The cyclic division model over an arbitrary coefficient field -/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable (k : Type*) [Field k] (m : ℕ)

local notation "L" => RationalVarField k (Fin (m + 1))
local notation "K" => RationalRotationFixed k m
local notation "c" => Fin (m + 1)
local notation "BIdx" => (Fin (m + 1) × Fin (m + 1))
local notation "σ" => rationalFixedRotation k m

/-- The wrapped cyclic division ring over the fixed field with a Laurent parameter. -/
noncomputable abbrev RationalCyclicDivision := cycS (scalarCyclicRho σ) (m := m)

/-- A basis, indexed by `Fin (m + 1)`, of the rational function field over the fixed field of the
rotation. -/
noncomputable def constantBasis : Basis c K L :=
  Module.finBasisOfFinrankEq K L (rationalRotationFixed_degree k m)

/-- The rotation over the fixed field satisfies `σ ^ (m + 1) = 1`. -/
theorem rotation_pow : σ ^ (m + 1) = 1 := by
  exact (congrArg (fun j : ℕ => σ ^ j)
    (orderOf_rationalFixedRotation k m).symm).trans (pow_orderOf_eq_one σ)

/-- A basis over the central Laurent field, indexed by the wrap and constant coordinates. -/
noncomputable def rationalCyclicBasis :
    Basis BIdx (Laur K) (RationalCyclicDivision k m) :=
  cyclicLaurBasis σ (rotation_pow k m) (constantBasis k m)

/-- The dimension of the cyclic division ring over the central Laurent field. -/
theorem rationalCyclic_finrank :
    Module.finrank (Laur K) (RationalCyclicDivision k m) = (m + 1) ^ 2 := by
  rw [Module.finrank_eq_card_basis (rationalCyclicBasis k m), Fintype.card_prod,
    Fintype.card_fin, pow_two]

/-- The splitting representation over the constant rational function field with the wrap. -/
noncomputable def rationalCyclicSplit :
    RationalCyclicDivision k m →+* Matrix c c (Laur L) :=
  Subring.subtype _

/-- The splitting representation of the rational cyclic division ring is injective. -/
theorem rationalCyclicSplit_injective : Function.Injective (rationalCyclicSplit k m) :=
  Subtype.val_injective

/-- A wrapped basis element in the cyclic division ring. -/
noncomputable def rationalCyclicBasisEntry (j : BIdx) : RationalCyclicDivision k m :=
  cyclicSplitBasisEntry σ (orderOf_rationalFixedRotation k m) (constantBasis k m) j

/-- The split coordinates of the basis give a linear change to ordinary matrix entries. -/
theorem rationalCyclic_splitBasis_isUnit :
    IsUnit (Matrix.of fun i j : BIdx =>
      rationalCyclicSplit k m (rationalCyclicBasisEntry k m j) i.1 i.2) :=
  cyclicSplitBasis_isUnit σ (orderOf_rationalFixedRotation k m) (constantBasis k m)

end Counting
