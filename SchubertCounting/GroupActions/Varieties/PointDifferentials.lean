module

public import SchubertCounting.GroupActions.Varieties.PointDerivations
public import TauCeti.RingTheory.Derivation.DualNumber
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import TauCeti.Algebra.Lie.AdjointAction.Basic
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.Pair

/-! # Differential criteria in point coordinates

The coefficient synonym for point derivations agrees with an existing algebra tower.
Consequently surjective or bijective precomposition of point derivations detects smoothness
or etaleness through the residue-field criteria.

## Main results

* `GroupActions.smooth_of_surjective_pointDerivations`: point derivations detect smoothness.
* `GroupActions.etale_of_bijective_pointDerivations`: point derivations detect etaleness.
* `GroupActions.pointPrecomp_surjective_of_smooth`: formal smoothness lifts point derivations.
-/

@[expose] public section

namespace GroupActions

noncomputable section

universe u v w x

section Points

variable {R : Type u} {A : Type v} {B : Type w} {C : Type x}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- A formally smooth algebra morphism lifts every derivation at a coefficient-valued point. -/
theorem pointPrecomp_surjective_of_smooth (f : A →ₐ[R] B) (g : B →ₐ[R] C)
    (hf : f.toRingHom.FormallySmooth) :
    Function.Surjective (pointDerivationPrecomp f g) := by
  intro d
  let ψ : A →ₐ[R] DualNumber C :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift R A (PointAlgebra (g.comp f)) d).val
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algHom f
  let : Algebra.FormallySmooth A B := hf
  let : Algebra A (DualNumber C) := ψ.toRingHom.toAlgebra
  let : IsScalarTower R A (DualNumber C) := IsScalarTower.of_algHom ψ
  let : Algebra A C := inferInstanceAs (Algebra A (PointAlgebra (g.comp f)))
  let : Algebra B C := g.toRingHom.toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R B C := IsScalarTower.of_algHom g
  let c : B →ₐ[A] C := { g.toRingHom with commutes' _ := rfl }
  let q : DualNumber C →ₐ[A] C :=
    { (TrivSqZeroExt.fstHom R C C).toRingHom with
      commutes' a := TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst
        (B := PointAlgebra (g.comp f)) (M := PointAlgebra (g.comp f)) d a }
  have hq : Function.Surjective q := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq C C⟩
  let l := Algebra.FormallySmooth.liftOfSurjective c q hq hnil
  let lR : B →ₐ[R] DualNumber C := l.restrictScalars R
  have hl : (TrivSqZeroExt.fstHom R C C).comp lR = g := by
    ext b
    exact Algebra.FormallySmooth.liftOfSurjective_apply c q hq hnil b
  let e : Derivation R B (PointAlgebra g) :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift R B (PointAlgebra g)
      (M := PointAlgebra g)).symm ⟨lR, hl⟩
  refine ⟨e, ?_⟩
  ext a
  rw [pointDerivationPrecomp_apply]
  change (TauCeti.derivationToTrivSqZeroExtEquivLift R B (PointAlgebra g)
      (M := PointAlgebra g)).symm
    ⟨lR, hl⟩ (f a) = d a
  rw [TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply]
  have hla : lR (f a) = ψ a := by
    simpa only [lR, AlgHom.restrictScalars_apply, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using l.commutes a
  exact (congrArg TrivSqZeroExt.snd hla).trans
    (TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd
      (B := PointAlgebra (g.comp f)) (M := PointAlgebra (g.comp f)) d a)

end Points

section Towers

variable (R : Type u) (A : Type v) (B : Type w) (C : Type x)
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R B C] [IsScalarTower A B C]

/-- Surjectivity of point precomposition agrees with surjectivity for tower derivations. -/
theorem surjective_pointPrecomp_iff :
    Function.Surjective (pointDerivationPrecomp (IsScalarTower.toAlgHom R A B)
      (IsScalarTower.toAlgHom R B C)) ↔
    Function.Surjective (fun d : Derivation R B C => d.compAlgebraMap A) := by
  let e := pointDerivationOfTower R B C
  let E := (pointDerivationCongr (pointOfTower_comp R A B C)).trans
    (pointDerivationOfTower R A C)
  let P := pointDerivationPrecomp (IsScalarTower.toAlgHom R A B)
    (IsScalarTower.toAlgHom R B C)
  let D := fun d : Derivation R B C => d.compAlgebraMap A
  have hfun : E ∘ P = D ∘ e := funext fun d => pointDerivationOfTower_comp R A B C d
  calc
    Function.Surjective P ↔ Function.Surjective (E ∘ P) :=
      (EquivLike.comp_surjective P E).symm
    _ ↔ Function.Surjective (D ∘ e) := by rw [hfun]
    _ ↔ Function.Surjective D := EquivLike.surjective_comp e D

/-- Bijectivity of point precomposition agrees with bijectivity for tower derivations. -/
theorem bijective_pointPrecomp_iff :
    Function.Bijective (pointDerivationPrecomp (IsScalarTower.toAlgHom R A B)
      (IsScalarTower.toAlgHom R B C)) ↔
    Function.Bijective (fun d : Derivation R B C => d.compAlgebraMap A) := by
  let e := pointDerivationOfTower R B C
  let E := (pointDerivationCongr (pointOfTower_comp R A B C)).trans
    (pointDerivationOfTower R A C)
  let P := pointDerivationPrecomp (IsScalarTower.toAlgHom R A B)
    (IsScalarTower.toAlgHom R B C)
  let D := fun d : Derivation R B C => d.compAlgebraMap A
  have hfun : E ∘ P = D ∘ e := funext fun d => pointDerivationOfTower_comp R A B C d
  calc
    Function.Bijective P ↔ Function.Bijective (E ∘ P) :=
      (EquivLike.comp_bijective P E).symm
    _ ↔ Function.Bijective (D ∘ e) := by rw [hfun]
    _ ↔ Function.Bijective D := EquivLike.bijective_comp e D

end Towers

section Algebras

variable (R : Type u) (S : Type v) (T : Type w)
  [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Surjective point-derivation maps on every maximal residue field detect smoothness. -/
theorem smooth_of_surjective_pointDerivations [Algebra.Smooth R S] [Algebra.Smooth R T]
    [Algebra.FinitePresentation S T]
    (hmap : ∀ (ideal : Ideal T) [ideal.IsMaximal], Function.Surjective
      (pointDerivationPrecomp (IsScalarTower.toAlgHom R S T)
        (IsScalarTower.toAlgHom R T (IsLocalRing.ResidueField (Localization.AtPrime ideal))))) :
    Algebra.Smooth S T := by
  apply smooth_of_surjective_derivations R S T
  intro ideal hmaximal
  exact (surjective_pointPrecomp_iff R S T
    (IsLocalRing.ResidueField (Localization.AtPrime ideal))).mp (hmap ideal)

/-- Bijective point-derivation maps on every maximal residue field detect etaleness. -/
theorem etale_of_bijective_pointDerivations [Algebra.Smooth R S] [Algebra.Smooth R T]
    [Algebra.FinitePresentation S T]
    (hmap : ∀ (ideal : Ideal T) [ideal.IsMaximal], Function.Bijective
      (pointDerivationPrecomp (IsScalarTower.toAlgHom R S T)
        (IsScalarTower.toAlgHom R T (IsLocalRing.ResidueField (Localization.AtPrime ideal))))) :
    Algebra.Etale S T := by
  apply etale_of_bijective_derivations R S T
  intro ideal hmaximal
  exact (bijective_pointPrecomp_iff R S T
    (IsLocalRing.ResidueField (Localization.AtPrime ideal))).mp (hmap ideal)

end Algebras

end

end GroupActions
