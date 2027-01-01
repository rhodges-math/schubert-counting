module

public import SchubertCounting.Paper.CountingDeodharOpenLocal

/-! # The insertion-word torus is the affine principal open -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

noncomputable section

universe u
variable {n : ℕ} (k : Type u) [Field k] (a z : Equiv.Perm (Fin n))
variable (hz : (permutationCoxeterSystem n).BruhatLE z a)

local notation "B" => RichardsonCellRing k a z
local notation "L" => DeodharTorusRing k a z
local notation "C" => DeodharOpenRing k a z hz
local notation "Ω" => AlgebraicClosure k
local notation "D" => deodharGeometricReadback k a z hz
local notation "s" => deodharOpenElement k a z hz

/-- The torus point obtained by reading the universal frame on the principal open. -/
def deodharOpenReadback : L →ₐ[k] C :=
  (laurentTorusPointsEquiv k C).symm
    ⟨deodharReadParam (D).observationData
      (richardsonPointFrame a z (deodharOpenRestriction k a z hz)),
      deodharReadParam_isUnit _ _ (deodharOpenRestriction_readValue_isUnit k a z hz)⟩

private theorem deodharOpenReadback_eval (i : Fin (paramCount a z)) :
    deodharOpenReadback k a z hz (polynomialToLaurentTorus k (X i)) =
      deodharReadParam (D).observationData
          (richardsonPointFrame a z (deodharOpenRestriction k a z hz)) i := by
  let e := laurentTorusPointsEquiv (ι := Fin (paramCount a z)) k C
  let q : {q : Fin (paramCount a z) → C // ∀ i, IsUnit (q i)} :=
    ⟨deodharReadParam (D).observationData
      (richardsonPointFrame a z (deodharOpenRestriction k a z hz)),
      deodharReadParam_isUnit _ _ (deodharOpenRestriction_readValue_isUnit k a z hz)⟩
  change (e (e.symm q)).val i = q.val i
  rw [Equiv.apply_symm_apply]

private theorem deodharOpenPullback_comp_of_torusPoint (θ : L →ₐ[k] Ω) :
    (θ.comp (deodharOpenPullback k a z hz)).comp (deodharOpenReadback k a z hz) = θ := by
  let φ := deodharOpenPullback k a z hz
  let r := deodharOpenRestriction k a z hz
  let H := richardsonPointFrame a z r
  let e := laurentTorusPointsEquiv (ι := Fin (paramCount a z)) k Ω
  apply e.injective
  apply Subtype.ext
  funext i
  change (θ.comp φ) (deodharOpenReadback k a z hz (polynomialToLaurentTorus k (X i))) = (e θ).val i
  rw [deodharOpenReadback_eval]
  change (θ.comp φ).toRingHom (deodharReadParam (D).observationData H i) = (e θ).val i
  have hComp : φ.comp (deodharOpenRestriction k a z hz) = deodharTorusComorphism k a z hz :=
    deodharOpenPullback_comp_restriction k a z hz
  rw [deodharReadParam_map _ _ _ (deodharOpenRestriction_readValue_isUnit k a z hz),
    richardsonPointFrame_map, AlgHom.comp_assoc, hComp]
  exact ((D).read_torusPoint hz θ).2 i

/-- The regular parameter readback is a right inverse to pullback. -/
theorem deodharOpenPullback_comp_readback :
    (deodharOpenPullback k a z hz).comp (deodharOpenReadback k a z hz) = AlgHom.id k L := by
  apply AlgHom.ext
  intro x
  apply eq_of_all_algClosure_points (k := k)
  intro θ
  exact DFunLike.congr_fun (deodharOpenPullback_comp_of_torusPoint k a z hz θ) x

private theorem exists_deodharOpenTorusPoint (θ : C →ₐ[k] Ω) :
    ∃ f : L →ₐ[k] Ω, f.comp (deodharOpenPullback k a z hz) = θ := by
  let r := deodharOpenRestriction k a z hz
  let φ := deodharOpenPullback k a z hz
  have hRead :
      IsUnit (deodharReadValue (D).observationData (richardsonPointFrame a z (θ.comp r))) := by
    rw [← deodharOpenElement_eval k a z hz]
    exact (IsLocalization.Away.algebraMap_isUnit s).map θ.toRingHom
  obtain ⟨f, hf⟩ := (D).exists_torusPoint hz (θ.comp r) hRead
  refine ⟨f, IsLocalization.algHom_ext (Submonoid.powers s) ?_⟩
  change (f.comp φ).comp r = θ.comp r
  have hComp : φ.comp r = deodharTorusComorphism k a z hz :=
    deodharOpenPullback_comp_restriction k a z hz
  rw [AlgHom.comp_assoc, hComp]
  exact hf

/-- Pullback is injective since every geometric point of the principal open lifts to
the torus, and its affine coordinate ring is reduced. -/
theorem deodharOpenPullback_injective : Function.Injective (deodharOpenPullback k a z hz) := by
  intro x y hxy
  apply eq_of_all_algClosure_points (k := k)
  intro θ
  obtain ⟨f, hf⟩ := exists_deodharOpenTorusPoint k a z hz θ
  rw [← DFunLike.congr_fun hf x, ← DFunLike.congr_fun hf y]
  exact congrArg f hxy

/-- The coordinate-algebra isomorphism between the principal open and the parameter torus. -/
def deodharOpenAlgEquiv : C ≃ₐ[k] L :=
  AlgEquiv.ofBijective (deodharOpenPullback k a z hz)
    ⟨deodharOpenPullback_injective k a z hz, fun x =>
      ⟨deodharOpenReadback k a z hz x,
          DFunLike.congr_fun (deodharOpenPullback_comp_readback k a z hz) x⟩⟩

end

end Counting
