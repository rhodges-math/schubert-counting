import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Scheme images restricted to a chart containing the whole morphism -/

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {S X U Y : Scheme.{u}}

/-- When a diagram factors through an open chart, the kernel of that morphism
restricts to the kernel of its chart factor. -/
theorem open_chart_ker_comap (c : X ⟶ U) (j : U ⟶ Y) [IsOpenImmersion j]
    [QuasiCompact (c ≫ j)] : (c ≫ j).ker.comap j = c.ker := by
  let f := c ≫ j
  let I := f.ker
  have himage : Set.range f ⊆ Set.range j := by
    rintro y ⟨x, rfl⟩
    exact ⟨c x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  have hc : IsOpenImmersion.lift j f himage = c := by
    apply (cancel_mono j).mp
    exact IsOpenImmersion.lift_fac j f himage
  have hchart : IsPullback c (𝟙 _) j f := by
    rw [← hc]
    exact IsOpenImmersion.isPullback_lift_id f j himage
  let g := pullback.fst j I.subschemeι
  let k := pullback.snd j I.subschemeι
  have hbase : IsPullback g k j I.subschemeι := IsPullback.of_hasPullback _ _
  apply Scheme.IdealSheafData.ext
  funext W
  change g.ker.ideal W = c.ker.ideal W
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion I.subschemeι g k j hbase,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f c (𝟙 _) j hchart,
    Scheme.IdealSheafData.ker_subschemeι]

/-- If a scheme map is a closed immersion on its open chart, then on that open
chart every point of its scheme image already lifts to the source. -/
theorem factor_open_chart_image (c : X ⟶ U) (j : U ⟶ Y) [IsOpenImmersion j]
    [IsClosedImmersion c] [QuasiCompact (c ≫ j)]
    (p : S ⟶ U) (q : S ⟶ (c ≫ j).image)
    (h : p ≫ j = q ≫ (c ≫ j).imageι) :
    ∃ a : S ⟶ X, a ≫ c = p := by
  let f := c ≫ j
  let I := f.ker
  let g := pullback.fst j I.subschemeι
  let k := pullback.snd j I.subschemeι
  let p' := pullback.lift p q h
  have hC : g.ker = c.ker := open_chart_ker_comap c j
  let _ : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (pullback.fst j I.subschemeι))
  let a := IsClosedImmersion.lift c g hC.ge
  have ha : a ≫ c = g := IsClosedImmersion.lift_fac c g hC.ge
  exact ⟨p' ≫ a, (Category.assoc _ _ _).trans (ha ▸ pullback.lift_fst p q h)⟩

end Counting
