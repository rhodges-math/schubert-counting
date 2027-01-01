module

public import SchubertCounting.Paper.CountingCotangentScheme
public import SchubertCounting.Paper.CountingCotangentSmoothChart

/-! # Exact affine coordinates on the cotangent scheme -/

@[expose] public section

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open Opposite

namespace Counting

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem appTop_open_comp (f : X ⟶ Spec (.of k)) (V : X.Opens) :
    (V.ι ≫ f).appTop = f.appLE ⊤ V (by simp) ≫ V.topIso.inv := by
  rw [← cancel_mono V.topIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.Hom.comp_appTop, Category.assoc]
  have hV : V.ι.appTop ≫ V.topIso.hom = X.presheaf.map (homOfLE (x := V) le_top).op := by
    change X.presheaf.map (homOfLE (x := V.ι ''ᵁ ⊤) le_top).op ≫
      X.presheaf.map (eqToHom V.ι_image_top.symm).op = _
    rw [← Functor.map_comp]
    congr 1
  rw [hV]
  rfl

/-- A point of a smooth integral scheme belongs to a standard smooth member
of its directed affine cover. -/
theorem exists_cotangentOpen_standard [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [Smooth f] (p : X) :
    ∃ i : X.directedAffineCover.I₀, p ∈ Set.range (X.directedAffineCover.f i) ∧
      IsDomain (cotangentOpenRing i) ∧
      letI := cotangentOpenAlgebra f i
      Algebra.IsStandardSmooth k (cotangentOpenRing i) := by
  obtain ⟨U, hU, V, hV, hp, hle, hs⟩ := Smooth.exists_isStandardSmooth f p
  have htop : U = ⊤ := top_unique fun y _ => by
    rw [Subsingleton.elim y (f p)]
    exact hle hp
  subst U
  let i : X.directedAffineCover.I₀ := ⟨V, hV⟩
  have : Nonempty V.toScheme := ⟨⟨p, hp⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  refine ⟨i, ⟨⟨p, hp⟩, rfl⟩, inferInstanceAs (IsDomain Γ(V, ⊤)), ?_⟩
  let e := (Scheme.ΓSpecIso (.of k : CommRingCat)).symm.commRingCatIsoToRingEquiv
  let e' := V.topIso.symm.commRingCatIsoToRingEquiv
  have he : e.toRingHom.IsStandardSmooth :=
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv e).isStandardSmooth
  have he' : e'.toRingHom.IsStandardSmooth :=
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv e').isStandardSmooth
  change RingHom.IsStandardSmooth
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ f).appTop).hom
  rw [appTop_open_comp, ← Category.assoc, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact he'.comp (hs.comp he)

variable (f : X ⟶ Spec (.of k)) [Smooth f]

/-- Differential coordinates for an affine member of the cotangent cover. -/
abbrev CotangentOpenBasis (i : X.directedAffineCover.I₀) (ι : Type u) :=
  letI := cotangentOpenAlgebra f i
  Module.Basis ι (cotangentOpenRing i) Ω[cotangentOpenRing i⁄k]

/-- The cotangent chart expressed as a polynomial bundle in differential coordinates. -/
def cotangentPolynomialInclusion (i : X.directedAffineCover.I₀) {ι : Type u} [Fintype ι]
    (b : CotangentOpenBasis f i ι) :
    Spec (.of (MvPolynomial ι (cotangentOpenRing i))) ⟶ cotangentScheme f :=
  letI := cotangentOpenAlgebra f i
  Spec.map (CommRingCat.ofHom (affineCotangentChart b).toRingHom) ≫ cotangentAffineInclusion f i

/-- A polynomial cotangent chart is an open immersion. -/
instance (i : X.directedAffineCover.I₀) {ι : Type u} [Fintype ι]
    (b : CotangentOpenBasis f i ι) : IsOpenImmersion (cotangentPolynomialInclusion f i b) := by
  let := cotangentOpenAlgebra f i
  have : IsIso (Spec.map (CommRingCat.ofHom (affineCotangentChart b).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.map
      (affineCotangentChart b).toRingEquiv.toCommRingCatIso.hom.op))
  unfold cotangentPolynomialInclusion
  infer_instance

/-- The image of a polynomial cotangent chart is the preimage of its affine open. -/
theorem range_cotangentPolynomialInclusion (i : X.directedAffineCover.I₀) {ι : Type u} [Fintype ι]
    (b : CotangentOpenBasis f i ι) :
    Set.range (cotangentPolynomialInclusion f i b) =
      cotangentProjection f ⁻¹' Set.range (X.directedAffineCover.f i) := by
  let := cotangentOpenAlgebra f i
  let e := Scheme.Spec.mapIso (affineCotangentChart b).toRingEquiv.toCommRingCatIso.op
  change Set.range (cotangentAffineInclusion f i ∘ e.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.2 e.hom.surjective, Set.image_univ,
      range_cotangentAffineInclusion]

/-- Polynomial cotangent charts with exact differential coordinates cover
the cotangent scheme of a smooth integral variety. -/
theorem exists_cotangentPolynomialChart [IsIntegral X] (z : cotangentScheme f) :
    ∃ (i : X.directedAffineCover.I₀) (_ : IsDomain (cotangentOpenRing i))
      (m : ℕ) (x : ULift.{u} (Fin m) → cotangentOpenRing i)
      (b : CotangentOpenBasis f i (ULift.{u} (Fin m))),
      z ∈ Set.range (cotangentPolynomialInclusion f i b) ∧
      letI := cotangentOpenAlgebra f i
      ∀ j, b j = D k (cotangentOpenRing i) (x j) := by
  obtain ⟨i, hi, hd, hs⟩ := exists_cotangentOpen_standard f (cotangentProjection f z)
  let := cotangentOpenAlgebra f i
  have : Algebra.IsStandardSmooth k (cotangentOpenRing i) := hs
  obtain ⟨m, x, b, hb⟩ := exists_exact_kaehler_basis k (cotangentOpenRing i)
  refine ⟨i, hd, m, fun j => x j.down, b.reindex Equiv.ulift.symm, ?_, ?_⟩
  · rwa [range_cotangentPolynomialInclusion]
  · intro j
    exact (Module.Basis.reindex_apply b Equiv.ulift.symm j).trans (hb j.down)

end

end Counting
