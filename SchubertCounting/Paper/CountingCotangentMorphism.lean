module

public import SchubertCounting.Paper.CountingCotangentAffinePullback

/-! # Cotangent transitions specified by a ring homomorphism -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Counting

noncomputable section

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]

/-- The contravariant affine cotangent transition for a compatible ring map. -/
def affineCotangentMapOf (f : A →+* B) (hf : f.comp (algebraMap k A) = algebraMap k B)
    (he : f.FormallyEtale) : AffineCotangentRing k A →+* AffineCotangentRing k B := by
  letI : Algebra A B := f.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' hf.symm
  letI : Algebra.FormallyEtale A B := he
  exact affineCotangentMap k A B

/-- The cotangent transition restricts to the ring map on the base ring. -/
@[simp]
theorem affineCotangentMapOf_algebraMap (f : A →+* B)
    (hf : f.comp (algebraMap k A) = algebraMap k B) (he : f.FormallyEtale) (a : A) :
    affineCotangentMapOf f hf he (algebraMap A (AffineCotangentRing k A) a) =
      algebraMap B (AffineCotangentRing k B) (f a) := by
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' hf.symm
  have : Algebra.FormallyEtale A B := he
  exact affineCotangentMap_algebraMap k A B a

/-- The cotangent transition of the identity is the identity. -/
theorem affineCotangentMapOf_id (h : (RingHom.id A).comp (algebraMap k A) = algebraMap k A)
    (he : (RingHom.id A).FormallyEtale) :
    affineCotangentMapOf (RingHom.id A) h he = RingHom.id (AffineCotangentRing k A) := by
  exact affineCotangentMap_self k A

variable {C : Type*} [CommRing C] [Algebra k C]

/-- Cotangent transitions compose. -/
theorem affineCotangentMapOf_comp (f : A →+* B) (g : B →+* C)
    (hf : f.comp (algebraMap k A) = algebraMap k B)
    (hg : g.comp (algebraMap k B) = algebraMap k C)
    (hgf : (g.comp f).comp (algebraMap k A) = algebraMap k C)
    (he : f.FormallyEtale) (he' : g.FormallyEtale) (he'' : (g.comp f).FormallyEtale) :
    (affineCotangentMapOf g hg he').comp (affineCotangentMapOf f hf he) =
      affineCotangentMapOf (g.comp f) hgf he'' := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' hf.symm
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' hg.symm
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' hgf.symm
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale A B := he
  have : Algebra.FormallyEtale B C := he'
  have : Algebra.FormallyEtale A C := he''
  exact affineCotangentMap_trans k A B C

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.Smooth k A] in
/-- Above a formally étale map, the affine cotangent bundle of the target is the pullback of that of
the source. -/
theorem affineCotangentOf_isPullback (f : A →+* B)
    (hf : f.comp (algebraMap k A) = algebraMap k B) (he : f.FormallyEtale) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap B (AffineCotangentRing k B))))
      (Spec.map (CommRingCat.ofHom (affineCotangentMapOf f hf he)))
      (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCotangentRing k A)))) := by
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' hf.symm
  have : Algebra.FormallyEtale A B := he
  exact affineCotangent_isPullback k A B

end

end Counting
