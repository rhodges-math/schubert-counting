module

public import Mathlib.RingTheory.Grassmannian
public import SchubertCounting.FlagVarieties.Foundations.Flags.Field
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology

/-!
# Flags with finite projective quotients over rings

Each step is a Mathlib Grassmannian point with quotient rank `n-j`.
The steps are nested, with the usual zero and full endpoints. This is the
ring-valued incidence model for families of flags. Its base
change is `coordinateRingFlagBaseChange`
(`Schemes/FlagCoordinateBaseChange.lean`), and ring flags are
classified by the flag scheme in
`Schemes/FlagAffineRingClassification.lean`. Over a field the
equivalence below recovers the complete flags `CompleteFlag`.
-/

@[expose] public section

namespace FlagVarieties.Foundations

universe u v

/-- Nested Grassmannian points in the quotient convention. -/
structure RingFlag (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) where
  /-- The step of index `j`: a point of the Grassmannian of `M` with quotient of rank `n - j`. -/
  step : (j : Fin (n + 1)) → Module.Grassmannian R M (n - j.val)
  step_mono : Monotone (fun j => (step j).toSubmodule)
  step_zero : (step 0).toSubmodule = ⊥
  step_last : (step (Fin.last n)).toSubmodule = ⊤

namespace RingFlag

variable {R : Type u} [CommRing R] {M : Type v}
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- A ring flag is determined by the submodules underlying all its steps. -/
@[ext] theorem ext {F G : RingFlag R M n}
    (h : ∀ j, (F.step j).toSubmodule = (G.step j).toSubmodule) : F = G := by
  have hs : F.step = G.step := funext fun j => Module.Grassmannian.ext (h j)
  cases F
  cases G
  cases hs
  rfl

/-- The submodules of a ring flag are nested in their index order. -/
theorem step_le_step (F : RingFlag R M n) {i j : Fin (n + 1)} (h : i ≤ j) :
    (F.step i).toSubmodule ≤ (F.step j).toSubmodule := F.step_mono h

section Field

open Schubert.Geometry Module

variable {K : Type u} [Field K]

/-- The original field flag determines its Grassmannian incidence data. -/
noncomputable def ofFieldFlag (F : CompleteFlag K n) :
    RingFlag K (CoordinateSpace K n) n where
  step j :=
    { toSubmodule := F.step j
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq p := by
        rw [Module.rankAtStalk_eq_finrank_of_free]
        change finrank K (CoordinateSpace K n ⧸ F.step j) = n - j.val
        rw [Submodule.finrank_quotient, FieldFlags.step_finrank]
        simp [CoordinateSpace] }
  step_mono := F.step_mono
  step_zero := F.step_zero
  step_last := F.step_last


/-- Over a field, the stalk-rank condition is the quotient dimension. -/
theorem field_quotient_finrank (F : RingFlag K (CoordinateSpace K n) n)
    (j : Fin (n + 1)) :
    finrank K (CoordinateSpace K n ⧸ (F.step j).toSubmodule) = n - j.val := by
  have h := (F.step j).rankAtStalk_eq (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
  simpa using h

/-- The rank-j step of a coordinate ring flag over a field has vector-space dimension j. -/
theorem field_step_finrank (F : RingFlag K (CoordinateSpace K n) n)
    (j : Fin (n + 1)) : finrank K (F.step j).toSubmodule = j.val := by
  have hq := field_quotient_finrank F j
  have hdim := (F.step j).toSubmodule.finrank_quotient_add_finrank
  have hj := j.isLt
  rw [hq] at hdim
  simp only [CoordinateSpace, Module.finrank_pi, Fintype.card_fin] at hdim
  change (n - j.val) + finrank K (F.step j).toSubmodule = n at hdim
  omega

/-- Consecutive steps of a coordinate ring flag over a field are adjacent
in the subspace lattice. -/
theorem field_step_covBy (F : RingFlag K (CoordinateSpace K n) n) (i : Fin n) :
    (F.step i.castSucc).toSubmodule ⋖ (F.step i.succ).toSubmodule := by
  refine ⟨Submodule.lt_of_le_of_finrank_lt_finrank
    (F.step_mono (show i.castSucc ≤ i.succ from Nat.le_succ i.val)) ?_, ?_⟩
  · rw [field_step_finrank, field_step_finrank]
    exact Nat.lt_succ_self i.val
  · intro S hleft hright
    have h₁ := Submodule.finrank_lt_finrank_of_lt hleft
    have h₂ := Submodule.finrank_lt_finrank_of_lt hright
    rw [field_step_finrank] at h₁ h₂
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

/-- Recover the existing field flag from the ring incidence model. -/
def toFieldFlag (F : RingFlag K (CoordinateSpace K n) n) : CompleteFlag K n where
  step j := (F.step j).toSubmodule
  step_zero := F.step_zero
  step_last := F.step_last
  step_covBy := field_step_covBy F

/-- Extracting a complete field flag from a ring flag uses the same step submodules. -/
@[simp] theorem toFieldFlag_step (F : RingFlag K (CoordinateSpace K n) n)
    (j : Fin (n + 1)) : (toFieldFlag F).step j = (F.step j).toSubmodule := rfl

/-- Passing from a field flag to a ring flag and back recovers the original field flag. -/
@[simp] theorem toFieldFlag_ofFieldFlag (F : CompleteFlag K n) :
    toFieldFlag (ofFieldFlag F) = F := by
  apply FieldFlags.flag_ext
  rfl

/-- Passing from a coordinate ring flag to its field flag and back recovers the ring flag. -/
@[simp] theorem ofFieldFlag_toFieldFlag (F : RingFlag K (CoordinateSpace K n) n) :
    ofFieldFlag (toFieldFlag F) = F := by
  ext j
  rfl

/-- The two definitions of field-valued flags agree on their steps. -/
noncomputable def fieldEquiv :
    RingFlag K (CoordinateSpace K n) n ≃ CompleteFlag K n where
  toFun := toFieldFlag
  invFun := ofFieldFlag
  left_inv := ofFieldFlag_toFieldFlag
  right_inv := toFieldFlag_ofFieldFlag

end Field
end RingFlag
end FlagVarieties.Foundations
