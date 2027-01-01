module

public import SchubertCounting.Paper.CountingDeodharOpenEquiv
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # The characteristic-free insertion-word Deodhar torus as a dense open subscheme -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory BruhatIntervals.TypeA

noncomputable section

universe u

/-- The spectrum map induced by a localization followed by an isomorphism is an open immersion. -/
theorem specMap_open_of_awayEquiv {R S : Type u} [CommRing R] [CommRing S]
    (x : R) (e : Localization.Away x ≃+* S) (f : R →+* S)
    (h : ∀ r, e (algebraMap R (Localization.Away x) r) = f r) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  have he : (CommRingCat.ofHom (algebraMap R (Localization.Away x))) ≫ e.toCommRingCatIso.hom =
      CommRingCat.ofHom f := CommRingCat.hom_ext (RingHom.ext h)
  rw [← he, Spec.map_comp]
  infer_instance

/-- The image of such an immersion is the principal open of the inverted element. -/
theorem specMap_opensRange_of_awayEquiv {R S : Type u} [CommRing R] [CommRing S]
    (x : R) (e : Localization.Away x ≃+* S) (f : R →+* S)
    (h : ∀ r, e (algebraMap R (Localization.Away x) r) = f r)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] :
    (Spec.map (CommRingCat.ofHom f)).opensRange = PrimeSpectrum.basicOpen x := by
  have he : (CommRingCat.ofHom (algebraMap R (Localization.Away x))) ≫ e.toCommRingCatIso.hom =
      CommRingCat.ofHom f := CommRingCat.hom_ext (RingHom.ext h)
  apply SetLike.coe_injective
  change Set.range (Spec.map (CommRingCat.ofHom f)) = _
  rw [← he, Spec.map_comp]
  have hRange := Scheme.Hom.opensRange_comp_of_isIso (Spec.map e.toCommRingCatIso.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away x))))
  have hSet := congrArg
      (fun U : (Spec (CommRingCat.of R)).Opens => (U : Set (Spec (CommRingCat.of R)))) hRange
  exact hSet.trans (PrimeSpectrum.localization_away_comap_range (Localization.Away x) x)

/-- Over a domain, such a principal open is dense when the inverted element is nonzero. -/
theorem specMap_dense_of_awayEquiv {R S : Type u} [CommRing R] [CommRing S] [IsDomain R]
    (x : R) (e : Localization.Away x ≃+* S) (f : R →+* S)
    (h : ∀ r, e (algebraMap R (Localization.Away x) r) = f r) (hx : x ≠ 0)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] :
    DenseRange (Spec.map (CommRingCat.ofHom f)) := by
  have hSet :=
    congrArg (fun U : (Spec (CommRingCat.of R)).Opens => (U : Set (Spec (CommRingCat.of R))))
    (specMap_opensRange_of_awayEquiv x e f h)
  change Dense (Set.range (Spec.map (CommRingCat.ofHom f)))
  rw [show Set.range (Spec.map (CommRingCat.ofHom f)) =
    (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R))
    from hSet]
  apply (PrimeSpectrum.basicOpen x).isOpen.dense
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, fun e => hx (Ideal.mem_bot.mp e)⟩

variable {n : ℕ} (k : Type*) [Field k] (a z : Equiv.Perm (Fin n))
variable (hz : (permutationCoxeterSystem n).BruhatLE z a)

private theorem deodharOpenAlgEquiv_restriction_apply (r : RichardsonCellRing k a z) :
    deodharOpenAlgEquiv k a z hz
      (algebraMap (RichardsonCellRing k a z) (DeodharOpenRing k a z hz) r) =
      deodharTorusComorphism k a z hz r :=
  DFunLike.congr_fun (deodharOpenPullback_comp_restriction k a z hz) r

/-- The torus map for the insertion word is an open immersion in every characteristic. -/
instance deodharTorusMorphism_isOpenImmersion :
    IsOpenImmersion (deodharTorusMorphism k a z hz) :=
  specMap_open_of_awayEquiv _ (deodharOpenAlgEquiv k a z hz).toRingEquiv _
    (deodharOpenAlgEquiv_restriction_apply k a z hz)

end

end Counting
