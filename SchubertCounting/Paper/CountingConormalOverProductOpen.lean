import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Order.Hom.CompleteLattice

/-! # Finite products of open immersions over a common scheme -/

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u
variable {B : Scheme.{u}} {J : Type u} [Fintype J]
variable {F G : J → Over B} (f : ∀ j, F j ⟶ G j)
variable [∀ j, IsOpenImmersion (f j).left]

/-- In the relative product, impose each component's open membership condition. -/
def overProductOpen : (∏ᶜ G).left.Opens :=
  Finset.univ.inf fun j => (Pi.π G j).left ⁻¹ᵁ (f j).left.opensRange

/-- A point lies in the product open exactly when each component lies in the image of its open
immersion. -/
theorem mem_overProductOpen (x : (∏ᶜ G).left) :
    x ∈ overProductOpen f ↔ ∀ j, (Pi.π G j).left x ∈ Set.range (f j).left := by
  classical
  let U (j : J) := (Pi.π G j).left ⁻¹ᵁ (f j).left.opensRange
  have h (s : Finset J) : x ∈ s.inf U ↔ ∀ j ∈ s, x ∈ U j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.inf_insert, Opens.mem_inf, ih]
  exact (h Finset.univ).trans (by simp [U])

local notation "U" => overProductOpen f

private abbrev overProductOpenObj : Over B :=
  Over.mk ((U).ι ≫ (∏ᶜ G).hom)

private abbrev overProductOpenInclusion : overProductOpenObj f ⟶ ∏ᶜ G :=
  Over.homMk (U).ι rfl

private theorem overProductMap_range_subset :
    Set.range (Limits.Pi.map f).left ⊆ Set.range (U).ι := by
  rintro x ⟨y, rfl⟩
  rw [(U).range_ι]
  apply (mem_overProductOpen f _).mpr
  intro j
  have h := congrArg Over.Hom.left (Limits.Pi.map_π f j)
  change (Limits.Pi.map f).left ≫ (Pi.π G j).left = (Pi.π F j).left ≫ (f j).left at h
  exact ⟨(Pi.π F j).left y, (congrArg (fun g : (∏ᶜ F).left ⟶ (G j).left => g y) h).symm⟩

private def overProductToOpen : ∏ᶜ F ⟶ overProductOpenObj f :=
  Over.homMk (IsOpenImmersion.lift (U).ι (Limits.Pi.map f).left (overProductMap_range_subset f)) (by
    change _ ≫ (U).ι ≫ (∏ᶜ G).hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

private theorem overProductOpenComponent_range (j : J) :
    Set.range ((U).ι ≫ (Pi.π G j).left) ⊆ Set.range (f j).left := by
  rintro _ ⟨x, rfl⟩
  exact (mem_overProductOpen f ((U).ι x)).mp x.property j

private def overProductOpenComponent (j : J) : overProductOpenObj f ⟶ F j := by
  let l : (U).toScheme ⟶ (F j).left :=
    IsOpenImmersion.lift (f j).left ((U).ι ≫ (Pi.π G j).left) (overProductOpenComponent_range f j)
  have hL : l ≫ (f j).left = (U).ι ≫ (Pi.π G j).left := IsOpenImmersion.lift_fac _ _ _
  refine Over.homMk l ?_
  rw [← Over.w (f j), ← Category.assoc, hL, Category.assoc, Over.w]
  rfl

private def overProductOpenFrom : overProductOpenObj f ⟶ ∏ᶜ F :=
  Pi.lift (overProductOpenComponent f)

@[reassoc]
private theorem overProductOpenComponent_comp (j : J) :
    overProductOpenComponent f j ≫ f j = overProductOpenInclusion f ≫ Pi.π G j :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

@[reassoc]
private theorem overProductToOpen_comp :
    overProductToOpen f ≫ overProductOpenInclusion f = Limits.Pi.map f :=
  by
  apply Over.OverMorphism.ext
  change IsOpenImmersion.lift (U).ι (Limits.Pi.map f).left (overProductMap_range_subset f) ≫ (U).ι =
      _
  exact IsOpenImmersion.lift_fac _ _ _

@[reassoc]
private theorem overProductOpenFrom_comp :
    overProductOpenFrom f ≫ Limits.Pi.map f = overProductOpenInclusion f := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, overProductOpenFrom, Pi.lift_comp_π,
    overProductOpenComponent_comp]

/-- The product of the open immersions is the simultaneous open in the relative product. -/
def overProductOpenIso : ∏ᶜ F ≅ overProductOpenObj f where
  hom := overProductToOpen f
  inv := overProductOpenFrom f
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    apply Over.OverMorphism.ext
    apply (cancel_mono (f j).left).mp
    change (((overProductToOpen f ≫ overProductOpenFrom f) ≫ Pi.π F j) ≫ f j).left =
      (((𝟙 (∏ᶜ F)) ≫ Pi.π F j) ≫ f j).left
    congr 1
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Limits.Pi.map_π,
      ← Category.assoc (overProductOpenFrom f), overProductOpenFrom_comp, ← Category.assoc,
      overProductToOpen_comp, Limits.Pi.map_π]
  inv_hom_id := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (U).ι).mp
    change ((overProductOpenFrom f ≫ overProductToOpen f) ≫ overProductOpenInclusion f).left =
      ((𝟙 (overProductOpenObj f)) ≫ overProductOpenInclusion f).left
    congr 1
    rw [Category.id_comp, Category.assoc, overProductToOpen_comp, overProductOpenFrom_comp]

/-- The product of the open immersions factors through the product open. -/
theorem overProductMap_eq_iso_comp :
    (Limits.Pi.map f).left = (overProductOpenIso f).hom.left ≫ (U).ι :=
  (congrArg Over.Hom.left (overProductToOpen_comp f)).symm

/-- A finite product of open immersions over the base is an open immersion. -/
instance overProductMap_isOpenImmersion : IsOpenImmersion (Limits.Pi.map f).left := by
  rw [overProductMap_eq_iso_comp f]
  change IsOpenImmersion ((Over.forget B).map (overProductOpenIso f).hom ≫ (U).ι)
  infer_instance

/-- The image of a finite product of open immersions is the simultaneous open. -/
theorem overProductMap_opensRange : (Limits.Pi.map f).left.opensRange = U := by
  apply Opens.ext
  change Set.range (Limits.Pi.map f).left = (U : Set (∏ᶜ G).left)
  rw [overProductMap_eq_iso_comp f]
  have hr :=
      Scheme.Hom.opensRange_comp_of_isIso ((Over.forget B).map (overProductOpenIso f).hom) (U).ι
  exact (congrArg SetLike.coe hr).trans (U).range_ι

end

end Counting
