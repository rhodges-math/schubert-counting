module

public import SchubertCounting.Paper.CountingConormalAmbient
public import SchubertCounting.FlagVarieties.Flag.Proper
public import Mathlib.CategoryTheory.Limits.MorphismProperty

/-! # Separatedness of the flag and endomorphism product -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MorphismProperty FlagVarieties

noncomputable section

universe u

private theorem isSeparated_over_finite_product {S : Scheme.{u}} {J : Type u} [Fintype J]
    (F : J → CategoryTheory.Over S) (hF : ∀ j, IsSeparated (F j).hom) :
    IsSeparated (∏ᶜ F).hom := by
  let P : MorphismProperty Scheme.{u} := @IsSeparated
  let : P.HasOfPostcompProperty P := ⟨fun f g _ h => @IsSeparated.of_comp _ _ _ f g h⟩
  let F' (j : J) : P.Over ⊤ S := MorphismProperty.Over.mk ⊤ (F j).hom (hF j)
  let D := MorphismProperty.Over.forget P ⊤ S
  let e' (j : J) : D.obj (F' j) ≅ F j :=
    CategoryTheory.Over.isoMk (Iso.refl _) (Category.id_comp _)
  let e := (PreservesProduct.iso D F').trans (Pi.mapIso e')
  let V : P.Over ⊤ S := ∏ᶜ F'
  have hP : IsSeparated (D.obj V).hom := V.prop
  rw [← CategoryTheory.Over.w e.inv]
  change IsSeparated ((CategoryTheory.Over.forget S).map e.inv ≫ (D.obj V).hom)
  let : IsSeparated (D.obj (∏ᶜ F')).hom := hP
  infer_instance

variable (k : Type u) [CommRing k] {ι : Type u} [Fintype ι] {n : ℕ}

/-- The ambient product is separated over the base. -/
instance conormalAmbientOver_isSeparated : IsSeparated (conormalAmbientOver k ι n).hom := by
  apply isSeparated_over_finite_product
  intro j
  cases j with
  | none =>
    change IsSeparated
        (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (ι × Fin n × Fin n) k))))
    infer_instance
  | some a =>
    change IsSeparated (FlagScheme.toSpec k n)
    infer_instance

/-- The ambient scheme is separated. -/
instance conormalAmbient_isSeparated : (conormalAmbient k ι n).IsSeparated := by
  constructor
  rw [← terminal.comp_from (conormalAmbientOver k ι n).hom]
  infer_instance

end

end Counting
