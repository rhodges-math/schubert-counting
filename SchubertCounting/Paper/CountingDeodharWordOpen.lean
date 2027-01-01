module

public import SchubertCounting.Paper.CountingDeodharInsertionOpen
public import SchubertCounting.Paper.CountingDeodharWordOpenAlg

/-! # The positive Deodhar component for an arbitrary reduced word is an open dense torus -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory BruhatIntervals.TypeA FlagVarieties Matrix

noncomputable section

universe u
variable {n : ℕ} (k : Type u) [Field k] (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
local notation "cs" => permutationCoxeterSystem n
local notation "a" => CoxeterSystem.wordProd (permutationCoxeterSystem n) word
local notation "R" => RichardsonCellRing k a z
local notation "L" => DeodharTorusRing k a z
local notation "C" => DeodharWordOpenRing k word z

variable (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))

local notation "ρ" => deodharWordTorusComorphism (k := k) word z hred hz
local notation "s" => deodharWordOpenElement k word z

/-- The torus morphism for the specified reduced word. -/
def deodharWordTorusMorphism : deodharTorusScheme k a z ⟶ richardsonCellScheme k a z :=
  Spec.map (CommRingCat.ofHom (ρ).toRingHom)

private theorem deodharWordOpenAlgEquiv_restrict_apply (r : R) :
    deodharWordOpenAlgEquiv k word z hred hz (algebraMap R C r) = ρ r :=
  DFunLike.congr_fun (deodharWordOpenPullback_comp_restriction k word z hred hz) r

/-- The positive Deodhar chart for any reduced word is an open immersion in arbitrary
characteristic. -/
instance deodharWordTorusMorphism_isOpenImmersion :
    IsOpenImmersion (deodharWordTorusMorphism k word z hred hz) :=
  specMap_open_of_awayEquiv s (deodharWordOpenAlgEquiv k word z hred hz).toRingEquiv (ρ).toRingHom
    (deodharWordOpenAlgEquiv_restrict_apply k word z hred hz)

/-- The image is the principal open defined by the polynomial product of word readings. -/
theorem deodharWordTorusMorphism_opensRange :
    (deodharWordTorusMorphism k word z hred hz).opensRange = PrimeSpectrum.basicOpen s := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (ρ).toRingHom)) :=
    deodharWordTorusMorphism_isOpenImmersion k word z hred hz
  exact specMap_opensRange_of_awayEquiv s (deodharWordOpenAlgEquiv k word z hred hz).toRingEquiv
    (ρ).toRingHom
    (deodharWordOpenAlgEquiv_restrict_apply k word z hred hz)

/-- The positive Deodhar component is dense in the open Richardson stratum. -/
theorem deodharWordTorusMorphism_denseRange :
    DenseRange (deodharWordTorusMorphism k word z hred hz) := by
  let : IsDomain R := richardsonCellRing_isDomain k a z hz
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (ρ).toRingHom)) :=
    deodharWordTorusMorphism_isOpenImmersion k word z hred hz
  exact specMap_dense_of_awayEquiv s (deodharWordOpenAlgEquiv k word z hred hz).toRingEquiv
    (ρ).toRingHom
    (deodharWordOpenAlgEquiv_restrict_apply k word z hred hz)
    (deodharWordOpenElement_ne_zero k word z hred hz)

/-- The torus is isomorphic to the dense open positive Deodhar component for the chosen word. -/
def deodharWordTorusIsoOpen :
    deodharTorusScheme k a z ≅ (deodharWordTorusMorphism k word z hred hz).opensRange.toScheme :=
  (deodharWordTorusMorphism k word z hred hz).isoOpensRange

/-- The morphism is the ordered product of the shears at the computed omitted roots, followed
by the permutation frame of the lower endpoint, over every coefficient algebra. -/
theorem deodharWordTorusMorphism_orderedFlag {A : Type u} [CommRing A] [Algebra k A]
    (f : L →ₐ[k] A) :
    let H := richardsonPointFrame a z (f.comp ρ)
    let q : ℕ → A := deodharTorusParams a z f
    let F : Matrix (Fin n) (Fin n) A := shearProd ((shearRoots word z).map Prod.swap) q *
        permBlock z
    let hF : IsUnit F.det :=
      Eq.mp (congrArg (fun M : Matrix (Fin n) (Fin n) A => IsUnit M.det)
        (deodharWordMatrix_eq_orderedShears hred hz q)) (deodharWordMatrix_det_isUnit hred hz q)
    matrixFlag H (richardsonPointFrame_det_isUnit a z (f.comp ρ)) = matrixFlag F hF :=
  (deodharWordTorusComorphism_flag word z hred hz f).trans
    (matrixFlag_congr' (deodharWordMatrix_eq_orderedShears hred hz (deodharTorusParams a z f)))

end

end Counting
