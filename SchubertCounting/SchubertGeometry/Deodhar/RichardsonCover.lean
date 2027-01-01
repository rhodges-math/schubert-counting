module

public import SchubertCounting.SchubertGeometry.Deodhar.ComponentCover

/-! # Deodhar covers of open Richardson strata

The distinguished Deodhar components cover the ordinary Schubert cell by their flag images, and
those with final product `v` cover exactly the open Richardson stratum.

See R. J. Marsh and K. Rietsch, *Parametrizations of flag varieties*, Proposition 5.2.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry ReductiveGroups SchubertGeometry GroupActions
open BruhatIntervals Topology
noncomputable section
attribute [local irreducible] wordCellExtensionIso wordCellStep rankOneCellProjection
  rankOneLiftIso GroupActions.Variety.mapPoints wordCellProjection
namespace SchubertGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K)

private theorem flagCell_range_eq {a b : G.weylGroup} (h : a = b) :
    Set.range (schubertCellInclusion G a).left =
      Set.range (schubertCellInclusion G b).left := by
  subst b
  rfl

/-- Distinguished Deodhar components cover the ordinary cell by their flag images. -/
theorem deodharInclusions_cover (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) :
    (⋃ e : {e : Subexpression word // IsDistinguished (weylCoxeterSystem G.rootBase) e},
      Set.range (deodharInclusion G e.val hred).left) =
        Set.range (schubertCellInclusion G (simpleWeylWord G.rootBase word)).left := by
  let i := schubertCellInclusion G (simpleWeylWord G.rootBase (word.take word.length))
  have he (e : Subexpression word) : Set.range (deodharInclusion G e hred).left =
      i.left '' Set.range (deodharPrefixInclusion G e hred word.length).left := by
    rw [← Set.range_comp]
    rfl
  simp_rw [he]
  rw [← Set.image_iUnion, deodharPrefix_supports_cover G word hred word.length (le_refl _),
    Set.image_univ]
  exact flagCell_range_eq G (congrArg (simpleWeylWord G.rootBase)
    (show word.take word.length = word from List.take_length))

private theorem deodhar_final_points {word : List G.rootBase.support}
    (e : Subexpression word) (hred : (weylCoxeterSystem G.rootBase).IsReduced word)
    (x : (deodharComponent G e hred).points) :
    Variety.mapPoints (deodharInclusion G e hred) x ∈
      Set.range (Variety.mapPoints (oppositeSchubertCellInclusion G
        (e.prefixProd (weylCoxeterSystem G.rootBase) word.length))) := by
  let y : (wordCell G word word.length).points :=
    Variety.mapPoints (deodharPrefixInclusion G e hred word.length) x
  have hc := Variety.mapPoints_comp (X := deodharComponent G e hred)
    (Y := wordCell G word word.length) (Z := flagVariety G)
    (deodharPrefixInclusion G e hred word.length)
    (schubertCellInclusion G (simpleWeylWord G.rootBase (word.take word.length))) x
  have hx := (mem_deodharPrefix_points G e hred word.length y).mp ⟨x, rfl⟩
  have hop := hx (Fin.last word.length)
  rw [wordCellProjection_self G word hred word.length, Category.id_comp] at hop
  change Variety.mapPoints
    (schubertCellInclusion G (simpleWeylWord G.rootBase (word.take word.length))) y ∈ _ at hop
  rw [← hc] at hop
  exact hop

private theorem deodhar_final_range {word : List G.rootBase.support}
    (e : Subexpression word) (hred : (weylCoxeterSystem G.rootBase).IsReduced word) :
    Set.range (deodharInclusion G e hred).left ⊆
      Set.range (oppositeSchubertCellInclusion G
        (e.prefixProd (weylCoxeterSystem G.rootBase) word.length)).left := by
  apply Variety.range_subset_of_mapPoints
  rintro _ ⟨x, rfl⟩
  exact deodhar_final_points G e hred x

private theorem cover_intersection {ι W X : Type*} (P : ι → Prop)
    (S : ι → Set X) (C : Set X) (O : W → Set X) (index : ι → W)
    (hcover : (⋃ i : {i : ι // P i}, S i.val) = C)
    (hmem : ∀ i, S i ⊆ O (index i))
    (hdis : ∀ {a b : W} {x : X}, x ∈ O a → x ∈ O b → a = b) (w : W) :
    (⋃ i : {i : ι // P i ∧ index i = w}, S i.val) = C ∩ O w := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    constructor
    · rw [← hcover]
      exact Set.mem_iUnion.mpr ⟨⟨i.val, i.property.1⟩, hi⟩
    · exact i.property.2 ▸ hmem i.val hi
  · intro hx
    have hc := hx.1
    rw [← hcover] at hc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨⟨i.val, i.property, hdis (hmem i.val hi) hx.2⟩, hi⟩

/-- The components with final product v cover exactly the open Richardson stratum. -/
theorem deodharRichardson_cover (word : List G.rootBase.support)
    (hred : (weylCoxeterSystem G.rootBase).IsReduced word) (v : G.weylGroup) :
    (⋃ e : {e : Subexpression word // IsDistinguished (weylCoxeterSystem G.rootBase) e ∧
        e.prefixProd (weylCoxeterSystem G.rootBase) word.length = v},
      Set.range (deodharInclusion G e.val hred).left) =
        Set.range (richardsonCellInclusion G v (simpleWeylWord G.rootBase word)).left := by
  have h := cover_intersection (IsDistinguished (weylCoxeterSystem G.rootBase))
    (fun e : Subexpression word => Set.range (deodharInclusion G e hred).left)
    (Set.range (schubertCellInclusion G (simpleWeylWord G.rootBase word)).left)
    (fun w : G.weylGroup => Set.range (oppositeSchubertCellInclusion G w).left)
    (fun e : Subexpression word => e.prefixProd (weylCoxeterSystem G.rootBase) word.length)
    (deodharInclusions_cover G word hred) (fun e => deodhar_final_range G e hred)
    (fun ha hb => oppositeSchubertCells_disjoint G ha hb) v
  exact h.trans (richardsonCellInclusion_range G v (simpleWeylWord G.rootBase word)).symm

end SchubertGeometry
