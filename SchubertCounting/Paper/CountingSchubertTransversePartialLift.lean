module

public import SchubertCounting.Paper.CountingSchubertTransversePartialProjection
public import SchubertCounting.Paper.CountingSchubertTransversePartialAdapted

/-! # Lifting the projection on partial flag pivot charts -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

private theorem retainedQuotientProduct_hom_ext {s : ℕ} (d : Fin s → Fin (n + 1))
    {X : Scheme.{u}} (f g : X ⟶ (retainedQuotientProduct R n d).left)
    (hbase : f ≫ (retainedQuotientProduct R n d).hom =
      g ≫ (retainedQuotientProduct R n d).hom)
    (h : ∀ i, f ≫ retainedQuotientStep R d i = g ≫ retainedQuotientStep R d i) : f = g := by
  induction s with
  | zero =>
    change f ≫ 𝟙 _ = g ≫ 𝟙 _ at hbase
    simpa only [Category.comp_id] using hbase
  | succ s ih =>
    let d₀ (j : Fin s) := d j.castSucc
    let P := retainedQuotientProduct R n d₀
    let q := selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)
    let f' : X ⟶ pullback P.hom q := f
    let g' : X ⟶ pullback P.hom q := g
    change f' = g'
    apply pullback.hom_ext
    · apply ih d₀
      · change f' ≫ pullback.fst P.hom q ≫ P.hom =
          g' ≫ pullback.fst P.hom q ≫ P.hom at hbase
        simpa only [Category.assoc] using hbase
      · intro i
        have e : retainedQuotientStep R d i.castSucc =
            pullback.fst P.hom q ≫ retainedQuotientStep R d₀ i := by
          conv_lhs => unfold retainedQuotientStep
          exact Fin.lastCases_castSucc i
        have hi := h i.castSucc
        rw [e] at hi
        change f' ≫ pullback.fst P.hom q ≫ retainedQuotientStep R d₀ i =
          g' ≫ pullback.fst P.hom q ≫ retainedQuotientStep R d₀ i at hi
        simpa only [Category.assoc] using hi
    · have e : retainedQuotientStep R d (Fin.last s) = pullback.snd P.hom q := by
        unfold retainedQuotientStep
        exact Fin.lastCases_last
      have hl := h (Fin.last s)
      rw [e] at hl
      exact hl

/-- Incoming maps to the partial flag scheme are determined by the structure
map and the retained quotient morphisms. -/
theorem partialFlagScheme_hom_ext {s : ℕ} (d : Fin s → Fin (n + 1)) {X : Scheme.{u}}
    (f g : X ⟶ partialFlagScheme R d)
    (hb : f ≫ partialFlagToSpec R d = g ≫ partialFlagToSpec R d)
    (h : ∀ i, f ≫ partialFlagStep R d i = g ≫ partialFlagStep R d i) : f = g := by
  let m : partialFlagScheme R d ⟶ (retainedQuotientProduct R n d).left :=
    (completeToRetainedQuotient R n d).left.imageι
  let _ : Mono m := inferInstanceAs (Mono (completeToRetainedQuotient R n d).left.imageι)
  apply (cancel_mono m).mp
  apply retainedQuotientProduct_hom_ext d
  · rw [Category.assoc, Category.assoc]
    exact hb
  · intro i
    rw [Category.assoc, Category.assoc]
    exact h i

end Counting
