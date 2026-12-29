import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Zero

/-! # Universal injectivity from closed points

For a separated morphism of finite-type schemes over an algebraically closed field,
injectivity on closed points forces the diagonal to contain the entire Jacobson fiber product.
-/

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-- Injectivity on closed points detects universal injectivity for separated morphisms
whose source is locally of finite type over an algebraically closed field. -/
theorem universallyInjective_of_closedPoints {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (morphism : X ⟶ Y) (base : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType (morphism ≫ base)] [IsSeparated morphism]
    (hinjective : Set.InjOn morphism (closedPoints X)) : UniversallyInjective morphism := by
  have := locallyOfFiniteType_of_comp morphism base
  let Z := pullback morphism morphism
  let structureMap : Z ⟶ Spec (.of K) := pullback.fst morphism morphism ≫ morphism ≫ base
  have : LocallyOfFiniteType structureMap := by dsimp [structureMap]; infer_instance
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace structureMap
  have hclosed : IsClosed (Set.range (pullback.diagonal morphism)) :=
    (pullback.diagonal morphism).isClosedEmbedding.isClosed_range
  have hpoints : closedPoints Z ⊆ Set.range (pullback.diagonal morphism) := by
    intro z hz
    let point := pointOfClosedPoint structureMap z hz
    let first := point ≫ pullback.fst morphism morphism
    let second := point ≫ pullback.snd morphism morphism
    have hfirst : first ≫ (morphism ≫ base) = 𝟙 _ := by
      simpa [first, structureMap, Category.assoc] using
        pointOfClosedPoint_comp structureMap z hz
    have hprojection : first ≫ morphism = second ≫ morphism := by
      simp only [first, second, Category.assoc, pullback.condition]
    have hsecond : second ≫ (morphism ≫ base) = 𝟙 _ := by
      rw [← Category.assoc, ← hprojection, Category.assoc, hfirst]
    have heq : first = second := by
      apply ext_of_apply_closedPoint_eq (morphism ≫ base) hfirst hsecond
      apply hinjective
        ((pointEquivClosedPoint (morphism ≫ base) ⟨first, hfirst⟩).2)
        ((pointEquivClosedPoint (morphism ≫ base) ⟨second, hsecond⟩).2)
      exact congrArg (fun f : Spec (.of K) ⟶ Y ↦ f (IsLocalRing.closedPoint K)) hprojection
    have hpoint : point = first ≫ pullback.diagonal morphism := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, first]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, ← heq, second]
    refine ⟨first (IsLocalRing.closedPoint K), ?_⟩
    change (first ≫ pullback.diagonal morphism) (IsLocalRing.closedPoint K) = z
    rw [← hpoint]
    exact pointOfClosedPoint_apply structureMap z hz _
  have hrange : Set.range (pullback.diagonal morphism) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← closure_closedPoints (X := Z)]
    exact closure_minimal hpoints hclosed
  exact (UniversallyInjective.iff_diagonal morphism).2 ⟨Set.range_eq_univ.1 hrange⟩

end AlgebraicGeometry
