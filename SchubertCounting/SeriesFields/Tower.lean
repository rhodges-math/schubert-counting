module

public import SchubertCounting.SeriesFields.PuiseuxClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-!
# The field `𝔽` of iterated Puiseux series

Starting with `ℂ`, we adjoin `s_b, …, s₁` in that order, at each step replacing a field `k` by the
Puiseux field `⋃_{a ≥ 1} k((s^{1/a}))`. `IterPuiseux n` is the field after `n`
steps; the field `𝔽` in `b` variables is `IterPuiseux b`. The variable adjoined last is the
outer one; it carries the index `0 : Fin (n + 1)` in the value group `ℚ^{n+1}`.

Each step preserves algebraic closedness (Newton–Puiseux), so every `IterPuiseux n` is
algebraically closed.
-/

@[expose] public section

namespace SeriesFields

/-- A field with a `ℂ`-algebra structure. -/
structure ComplexField where
  /-- The underlying type. -/
  carrier : Type
  /-- The field structure. -/
  [field : Field carrier]
  /-- The `ℂ`-algebra structure. -/
  [algebra : Algebra ℂ carrier]

attribute [instance] ComplexField.field ComplexField.algebra

/-- The tower of iterated Puiseux fields over `ℂ`. -/
noncomputable def puiseuxTower : ℕ → ComplexField
  | 0 => ⟨ℂ⟩
  | n + 1 =>
    @ComplexField.mk (puiseux (puiseuxTower n).carrier) _
      ((algebraMap (puiseuxTower n).carrier (puiseux (puiseuxTower n).carrier)).comp
        (algebraMap ℂ (puiseuxTower n).carrier)).toAlgebra

/-- **The field of iterated Puiseux series** in `n` variables over `ℂ`. -/
def IterPuiseux (n : ℕ) : Type := (puiseuxTower n).carrier

namespace IterPuiseux

/-- `IterPuiseux n` is a field. -/
noncomputable instance (n : ℕ) : Field (IterPuiseux n) := (puiseuxTower n).field

/-- `IterPuiseux n` is a `ℂ`-algebra. -/
noncomputable instance (n : ℕ) : Algebra ℂ (IterPuiseux n) := (puiseuxTower n).algebra

/-- `IterPuiseux 0` is `ℂ`. -/
def equivZero : IterPuiseux 0 ≃+* ℂ := RingEquiv.refl ℂ

/-- `IterPuiseux (n + 1)` is the Puiseux field over `IterPuiseux n`. -/
noncomputable def equivSucc (n : ℕ) : IterPuiseux (n + 1) ≃+* puiseux (IterPuiseux n) :=
  RingEquiv.refl (puiseux (IterPuiseux n))

/-- An element of `IterPuiseux (n + 1)` as a Hahn series over `IterPuiseux n`. -/
noncomputable def toHahn (n : ℕ) : IterPuiseux (n + 1) →+* HahnSeries ℚ (IterPuiseux n) :=
  (puiseux (IterPuiseux n)).val.toRingHom.comp (equivSucc n).toRingHom

/-- Viewing elements of `IterPuiseux (n + 1)` as Hahn series is injective. -/
theorem toHahn_injective (n : ℕ) : Function.Injective (toHahn n) := fun _ _ h =>
  Subtype.ext h

/-- Elements of `IterPuiseux (n + 1)` are Puiseux series over `IterPuiseux n`. -/
theorem toHahn_mem_puiseux (n : ℕ) (f : IterPuiseux (n + 1)) :
    toHahn n f ∈ puiseux (IterPuiseux n) := ((equivSucc n) f).2

/-- The element of `IterPuiseux (n + 1)` given by a Puiseux series over `IterPuiseux n`. -/
noncomputable def ofHahn (n : ℕ) (x : HahnSeries ℚ (IterPuiseux n))
    (hx : x ∈ puiseux (IterPuiseux n)) : IterPuiseux (n + 1) :=
  (equivSucc n).symm ⟨x, hx⟩

/-- A Puiseux series over `IterPuiseux n`, viewed in `IterPuiseux (n + 1)`, as a Hahn series. -/
@[simp]
theorem toHahn_ofHahn (n : ℕ) (x : HahnSeries ℚ (IterPuiseux n))
    (hx : x ∈ puiseux (IterPuiseux n)) : toHahn n (ofHahn n x hx) = x := rfl

/-- The constants `ℂ` are constant Puiseux series over `IterPuiseux n`. -/
theorem algebraMap_succ (n : ℕ) (z : ℂ) :
    toHahn n (algebraMap ℂ (IterPuiseux (n + 1)) z) =
      HahnSeries.single 0 (algebraMap ℂ (IterPuiseux n) z) :=
  algebraMap_puiseux_eq (IterPuiseux n) _

/-- `IterPuiseux n` has characteristic zero. -/
instance (n : ℕ) : CharZero (IterPuiseux n) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (IterPuiseux n)).injective

/-- **Algebraic closedness** of the iterated Puiseux fields. -/
instance isAlgClosed (n : ℕ) : IsAlgClosed (IterPuiseux n) := by
  induction n with
  | zero => exact Complex.isAlgClosed
  | succ n ih =>
    have := ih
    exact puiseux_isAlgClosed (k := IterPuiseux n)

end IterPuiseux

end SeriesFields
