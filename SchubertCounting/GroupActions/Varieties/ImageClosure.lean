module

public import SchubertCounting.GroupActions.Varieties.Dimension
public import SchubertCounting.GroupActions.Varieties.Factorization
public import SchubertCounting.GroupActions.Varieties.Subvarieties

/-! # Reduced closures of images

Every morphism of varieties factors dominantly through its reduced closed image.
The construction retains the original ambient inclusion and is irreducible when
the source is irreducible.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

namespace GroupActions.Variety

noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : GroupActions.Variety K}

/-- The closed subset underlying the closure of a morphism's image. -/
def imageClosureSet (f : X.toOver ⟶ Y.toOver) : Closeds Y.scheme :=
  ⟨closure (Set.range f.left), isClosed_closure⟩

/-- The reduced closed image of a morphism of varieties. -/
def imageClosureVariety (f : X.toOver ⟶ Y.toOver) : GroupActions.Variety K :=
  Y.closedSubvariety (imageClosureSet f)

/-- The inclusion of the reduced closed image into the original target. -/
def imageClosureInclusion (f : X.toOver ⟶ Y.toOver) :
    (imageClosureVariety f).toOver ⟶ Y.toOver :=
  Y.closedInclusion (imageClosureSet f)

/-- The inclusion of the reduced image closure is a closed immersion. -/
instance imageClosureInclusion_closed (f : X.toOver ⟶ Y.toOver) :
    IsClosedImmersion (imageClosureInclusion f).left :=
  inferInstanceAs (IsClosedImmersion (Y.closedInclusion (imageClosureSet f)).left)

/-- The image inclusion has the prescribed closed range. -/
theorem imageClosureInclusion_range (f : X.toOver ⟶ Y.toOver) :
    Set.range (imageClosureInclusion f).left = closure (Set.range f.left) :=
  Y.closedInclusion_range (imageClosureSet f)

/-- The image of a morphism lies in the range of the inclusion of its reduced closed image. -/
theorem imageClosure_subset (f : X.toOver ⟶ Y.toOver) :
    Set.range f.left ⊆ Set.range (imageClosureInclusion f).left := by
  rw [imageClosureInclusion_range]
  exact subset_closure

/-- The dominant factor of a morphism through its reduced closed image. -/
def imageClosureMap (f : X.toOver ⟶ Y.toOver) :
    X.toOver ⟶ (imageClosureVariety f).toOver := by
  letI : IsReduced X.toOver.left := inferInstanceAs (IsReduced X.scheme)
  exact Over.homMk
    (liftPreimmersion (imageClosureInclusion f).left f.left (imageClosure_subset f)) (by
      change liftPreimmersion (imageClosureInclusion f).left f.left
        (imageClosure_subset f) ≫ ((imageClosureInclusion f).left ≫ Y.toSpec) = X.toSpec
      rw [← Category.assoc, liftPreimmersion_fac]
      exact f.w)

/-- The closed-image factorization recovers the original scheme morphism. -/
theorem imageClosureMap_fac_left (f : X.toOver ⟶ Y.toOver) :
    (imageClosureMap f).left ≫ (imageClosureInclusion f).left = f.left := by
  have : IsReduced X.toOver.left := inferInstanceAs (IsReduced X.scheme)
  exact liftPreimmersion_fac (imageClosureInclusion f).left f.left (imageClosure_subset f)

private theorem imageClosureMap_range (f : X.toOver ⟶ Y.toOver) :
    (imageClosureInclusion f).left '' Set.range (imageClosureMap f).left =
      Set.range f.left := by
  have hval (a : X.scheme) :
      (imageClosureInclusion f).left ((imageClosureMap f).left a) = f.left a :=
    congrArg (fun m : X.scheme ⟶ Y.scheme => m a) (imageClosureMap_fac_left f)
  ext q
  constructor
  · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (hval a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(imageClosureMap f).left a, ⟨a, rfl⟩, hval a⟩

/-- The factor map to the reduced image closure is dominant. -/
instance imageClosureMap_dominant (f : X.toOver ⟶ Y.toOver) :
    IsDominant (imageClosureMap f).left := by
  constructor
  change Dense (Set.range (imageClosureMap f).left)
  apply (imageClosureInclusion f).left.isEmbedding.isInducing.dense_iff.mpr
  intro z
  rw [imageClosureMap_range]
  have hz : (imageClosureInclusion f).left z ∈ Set.range (imageClosureInclusion f).left :=
    ⟨z, rfl⟩
  rw [imageClosureInclusion_range] at hz
  exact hz

/-- The reduced image closure of an irreducible variety is irreducible. -/
instance imageClosureVariety_irreducible [IrreducibleSpace X.scheme]
    (f : X.toOver ⟶ Y.toOver) : IrreducibleSpace (imageClosureVariety f).scheme := by
  have hC : IsIrreducible (closure (Set.range f.left)) := by
    apply IsIrreducible.closure
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ X.scheme).image f.left
        f.left.continuous.continuousOn
  have hj : IsIrreducible (Set.range (imageClosureInclusion f).left) := by
    rw [imageClosureInclusion_range]
    exact hC
  have : IrreducibleSpace (Set.range (imageClosureInclusion f).left) :=
    Subtype.irreducibleSpace hj
  exact (imageClosureInclusion f).left.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    inferInstance

/-- The dimension of the closed image is the dimension of its underlying closed set. -/
theorem imageClosureVariety_dim (f : X.toOver ⟶ Y.toOver) :
    (imageClosureVariety f).dim = topologicalKrullDim (closure (Set.range f.left)) := by
  have he := (imageClosureInclusion f).left.isEmbedding.toHomeomorph.isHomeomorph
    |>.topologicalKrullDim_eq
  change (imageClosureVariety f).dim =
    topologicalKrullDim (Set.range (imageClosureInclusion f).left) at he
  rw [imageClosureInclusion_range] at he
  exact he

end
end GroupActions.Variety
