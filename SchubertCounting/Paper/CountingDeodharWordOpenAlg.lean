module

public import SchubertCounting.Paper.CountingDeodharWordTorusRead
public import SchubertCounting.Paper.CountingDeodharOpenLocal
public import SchubertCounting.Paper.CountingDeodharAffineOpenCriterion

/-! # The torus algebra of an arbitrary reduced word is a principal-open localization -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

noncomputable section

universe u
variable {n : ℕ} (k : Type u) [Field k] (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))

local notation "cs" => permutationCoxeterSystem n
local notation "a" => CoxeterSystem.wordProd (permutationCoxeterSystem n) word
local notation "ch" => Prod.snd (backwardScan word z)
local notation "R" => RichardsonCellRing k a z
local notation "L" => DeodharTorusRing k a z
local notation "Ω" => AlgebraicClosure k

/-- The polynomial product of the numerator and denominator pairs for the chosen word's
omissions, evaluated in the affine Richardson coordinate ring. -/
def deodharWordOpenElement : R :=
  deodharWordReadValue word ch (richardsonPointUpper a z (AlgHom.id k R))

/-- The value of the inverted element at a point is the readback value of its upper frame. -/
theorem deodharWordOpenElement_eval {A : Type u} [CommRing A] [Algebra k A] (p : R →ₐ[k] A) :
    p (deodharWordOpenElement k word z) =
      deodharWordReadValue word ch (richardsonPointUpper a z p) := by
  change p.toRingHom (deodharWordReadValue word ch (richardsonPointUpper a z (AlgHom.id k R))) = _
  rw [deodharWordReadValue_map, richardsonPointUpper_map, AlgHom.comp_id]

variable (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))

local notation "s" => deodharWordOpenElement k word z
local notation "ρ" => deodharWordTorusComorphism (k := k) word z hred hz

/-- The inverted element becomes a unit on the torus. -/
theorem deodharWordOpenElement_image_isUnit : IsUnit (ρ s) := by
  apply (isUnit_iff_all_algClosure_points_ne_zero (k := k) _).mpr
  intro f
  change (f.comp ρ) s ≠ 0
  rw [deodharWordOpenElement_eval]
  exact (deodharWordTorusPoint_read hred hz f).1.ne_zero

include hred hz in
/-- The inverted element is nonzero. -/
theorem deodharWordOpenElement_ne_zero : s ≠ 0 := by
  intro he
  have h := deodharWordOpenElement_image_isUnit k word z hred hz
  rw [he, map_zero] at h
  exact h.ne_zero rfl

/-- Regular functions on the positive component of the chosen reduced word. -/
abbrev DeodharWordOpenRing := Localization.Away s

local notation "C" => DeodharWordOpenRing k word z

/-- Restriction from the full open Richardson stratum to its positive component. -/
def deodharWordOpenRestriction : R →ₐ[k] C := IsScalarTower.toAlgHom k R C

/-- Pullback of functions on the positive component along the parameterization. -/
def deodharWordOpenPullback : C →ₐ[k] L :=
  IsLocalization.Away.liftAlgHom s (deodharWordOpenElement_image_isUnit k word z hred hz)

/-- Pullback agrees with the original torus map on all unrestricted regular functions. -/
theorem deodharWordOpenPullback_comp_restriction :
    (deodharWordOpenPullback k word z hred hz).comp (deodharWordOpenRestriction k word z) = ρ :=
  awayLiftAlgHom_comp_toAlgHom s ρ (deodharWordOpenElement_image_isUnit k word z hred hz)

/-- On the positive component, the read value of the restricted universal Richardson point is a
unit. -/
theorem deodharRestriction_readValue_isUnit :
    IsUnit (deodharWordReadValue word ch
        (richardsonPointUpper a z (deodharWordOpenRestriction k word z))) := by
  rw [← deodharWordOpenElement_eval]
  exact IsLocalization.Away.algebraMap_isUnit s

/-- The universal positive-component frame determines the Laurent chart variables. -/
def deodharWordOpenReadback : L →ₐ[k] C :=
  let U := richardsonPointUpper a z (deodharWordOpenRestriction k word z)
  (laurentTorusPointsEquiv k C).symm
    ⟨deodharWordReadParam hred hz U, deodharWordReadParam_isUnit hred hz U
      (deodharRestriction_readValue_isUnit k word z)⟩

private theorem deodharWordOpenReadback_eval (i : Fin (paramCount a z)) :
    deodharWordOpenReadback k word z hred hz (polynomialToLaurentTorus k (X i)) =
      deodharWordReadParam hred hz
          (richardsonPointUpper a z (deodharWordOpenRestriction k word z)) i := by
  let e := laurentTorusPointsEquiv (ι := Fin (paramCount a z)) k C
  let U := richardsonPointUpper a z (deodharWordOpenRestriction k word z)
  let q : {q : Fin (paramCount a z) → C // ∀ i, IsUnit (q i)} :=
    ⟨deodharWordReadParam hred hz U, deodharWordReadParam_isUnit hred hz U
      (deodharRestriction_readValue_isUnit k word z)⟩
  change (e (e.symm q)).val i = q.val i
  rw [Equiv.apply_symm_apply]

/-- Reading back the pullback of a point of the torus returns that point. -/
theorem deodharWordOpenReadback_point (f : L →ₐ[k] Ω) :
    (f.comp (deodharWordOpenPullback k word z hred hz)).comp
        (deodharWordOpenReadback k word z hred hz) = f := by
  let ϕ := deodharWordOpenPullback k word z hred hz
  let r := deodharWordOpenRestriction k word z
  let U := richardsonPointUpper a z r
  let e := laurentTorusPointsEquiv (ι := Fin (paramCount a z)) k Ω
  apply e.injective
  apply Subtype.ext
  funext j
  change (f.comp ϕ) (deodharWordOpenReadback k word z hred hz (polynomialToLaurentTorus k (X j))) =
      (e f).val j
  rw [deodharWordOpenReadback_eval]
  change (f.comp ϕ).toRingHom (deodharWordReadParam hred hz U j) = (e f).val j
  have hComp : ϕ.comp r = ρ := deodharWordOpenPullback_comp_restriction k word z hred hz
  rw [deodharWordReadParam_map hred hz _ _ (deodharRestriction_readValue_isUnit k word z),
    richardsonPointUpper_map, AlgHom.comp_assoc, hComp]
  exact (deodharWordTorusPoint_read hred hz f).2 j

/-- The coordinate algebra of the chosen word's positive component is its Laurent torus algebra. -/
def deodharWordOpenAlgEquiv : C ≃ₐ[k] L := by
  let : IsDomain R := richardsonCellRing_isDomain k a z hz
  refine AlgEquiv.ofBijective (deodharWordOpenPullback k word z hred hz)
    (awayLiftAlgHom_bijective_of_readback ρ s
      (deodharWordOpenElement_image_isUnit k word z hred hz)
      (deodharWordOpenReadback k word z hred hz) ?_
      (deodharWordOpenReadback_point k word z hred hz))
  intro θ hθ
  apply exists_deodharWordTorusPoint hred hz θ
  rwa [← deodharWordOpenElement_eval]

end

end Counting
