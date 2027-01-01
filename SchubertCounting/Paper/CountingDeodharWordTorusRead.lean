module

public import SchubertCounting.Paper.CountingDeodharWordTorusMap
public import SchubertCounting.Paper.CountingDeodharWordReadBackward

/-! # Regular word readings and comparison with algebra points of the torus -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA FlagVarieties Matrix

noncomputable section

universe u
variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "cs" => permutationCoxeterSystem n

variable {word : List (Fin (n - 1))} {z : Equiv.Perm (Fin n)}
local notation "a" => CoxeterSystem.wordProd (permutationCoxeterSystem n) word
local notation "ch" => Prod.snd (backwardScan word z)

/-- Every parameter index is less than the number of read pairs of the backward scan. -/
theorem deodharWordRead_indexLt (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (A : Mat R) (j : Fin (paramCount a z)) :
    j.val < (deodharWordReadPairs word ch A).length := by
  rw [length_deodharWordReadPairs _ (length_backwardScan word z),
      deodharWord_omissionCount_eq hred hz]
  exact j.isLt

/-- The numerator and denominator of the parameter at an omission, with the chart's
finite coordinate indexing. -/
def deodharWordReadPairAt (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (A : Mat R) (j : Fin (paramCount a z)) : R × R :=
  (deodharWordReadPairs word ch A)[j.val]'(deodharWordRead_indexLt hred hz A j)

private theorem deodharWordReadPairAt_map (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (f : R →+* S) (A : Mat R) (j : Fin (paramCount a z)) :
    Prod.map f f (deodharWordReadPairAt hred hz A j) =
        deodharWordReadPairAt hred hz (A.map f) j := by
  have he := congrArg (fun l : List (S × S) => l[j.val]?) (deodharWordReadPairs_map f word ch A)
  have hLen : j.val < ((deodharWordReadPairs word ch A).map (Prod.map f f)).length := by
    simpa only [List.length_map] using deodharWordRead_indexLt hred hz A j
  apply Option.some.inj
  simpa only [List.getElem?_eq_getElem hLen,
    List.getElem?_eq_getElem (deodharWordRead_indexLt hred hz (A.map f) j),
    List.getElem_map, deodharWordReadPairAt] using he

/-- Readback of a parameter where the regular observation product is a unit. -/
def deodharWordReadParam (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (A : Mat R) (j : Fin (paramCount a z)) : R :=
  let p := deodharWordReadPairAt hred hz A j
  Ring.inverse p.1 * p.2

private theorem deodharWordReadPairAt_units (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (A : Mat R)
    (hRead : IsUnit (deodharWordReadValue word ch A)) (j : Fin (paramCount a z)) :
    IsUnit (deodharWordReadPairAt hred hz A j).1 ∧ IsUnit (deodharWordReadPairAt hred hz A j).2 :=
  (isUnit_deodharWordReadValue_iff word ch A).mp hRead _ (List.getElem_mem _)

/-- The read parameters are units when the readback value is a unit. -/
theorem deodharWordReadParam_isUnit (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (A : Mat R)
    (hRead : IsUnit (deodharWordReadValue word ch A)) (j : Fin (paramCount a z)) :
    IsUnit (deodharWordReadParam hred hz A j) := by
  obtain ⟨h₁, h₂⟩ := deodharWordReadPairAt_units hred hz A hRead j
  change IsUnit
      (Ring.inverse (deodharWordReadPairAt hred hz A j).1 * (deodharWordReadPairAt hred hz A j).2)
  rw [Ring.inverse_of_isUnit h₁]
  exact (h₁.unit⁻¹).isUnit.mul h₂

/-- The read parameters commute with ring homomorphisms when the readback value is a unit. -/
theorem deodharWordReadParam_map (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (f : R →+* S) (A : Mat R)
    (hRead : IsUnit (deodharWordReadValue word ch A)) (j : Fin (paramCount a z)) :
    f (deodharWordReadParam hred hz A j) = deodharWordReadParam hred hz (A.map f) j := by
  have he := deodharWordReadPairAt_map hred hz f A j
  change f (Ring.inverse (deodharWordReadPairAt hred hz A j).1 *
      (deodharWordReadPairAt hred hz A j).2) = _
  rw [map_mul, map_ringInverse f (deodharWordReadPairAt_units hred hz A hRead j).1]
  exact congrArg (fun uv : S × S => Ring.inverse uv.1 * uv.2) he

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

/-- At every geometric point of the word torus, polynomial readback gives the
same unit tuple at the corresponding point of the Richardson stratum. -/
theorem deodharWordTorusPoint_read (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (f : DeodharTorusRing k a z →ₐ[k] K) :
    let U := richardsonPointUpper a z (f.comp (deodharWordTorusComorphism word z hred hz))
    IsUnit (deodharWordReadValue word ch U) ∧
      ∀ j, deodharWordReadParam hred hz U j = (laurentTorusPointsEquiv k K f).val j := by
  let p := f.comp (deodharWordTorusComorphism word z hred hz)
  let U := richardsonPointUpper a z p
  let q := deodharTorusParams a z f
  have hQ := deodharTorusParams_isUnit a z f
  obtain ⟨b, hb, hF⟩ := upperBorel_change_of_matrixFlag_eq (deodharWordMatrix_det_isUnit hred hz q)
    (richardsonPointFrame_det_isUnit a z p) (deodharWordTorusComorphism_flag word z hred hz f).symm
  have hFrame : U * permBlock (wordPerm word) = factorProd word ch q * b := by
    rw [← wordProd_eq_wordPerm, richardsonPointUpper_mul_perm]
    exact hF
  obtain ⟨hUnits, hParams⟩ := deodharWordReadPairs_of_factorProd word ch U
    (leftAscents_of_isReduced hred) (length_backwardScan word z)
        (richardsonPointUpper_inUpperBorel a z p)
    q hQ hb hFrame
  refine ⟨(isUnit_deodharWordReadValue_iff word ch U).mpr hUnits, fun j => ?_⟩
  have hE := congrArg (fun l : List K => l[j.val]?) hParams
  have h₁ : j.val <
      ((deodharWordReadPairs word ch U).map fun uv => Ring.inverse uv.1 * uv.2).length := by
    simpa only [List.length_map] using deodharWordRead_indexLt hred hz U j
  have h₂ : j.val < (List.ofFn fun i : Fin ((ch).count false) => q i).length := by
    rw [List.length_ofFn, deodharWord_omissionCount_eq hred hz]
    exact j.isLt
  have hVal : deodharWordReadParam hred hz U j = q j := by
    apply Option.some.inj
    simpa only [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      List.getElem_map, List.getElem_ofFn, deodharWordReadParam, deodharWordReadPairAt] using hE
  exact hVal.trans (deodharTorusParams_apply a z f j)

/-- Every readable field-valued Richardson point of the chosen word lifts to its torus. -/
theorem exists_deodharWordTorusPoint (hred : (permutationCoxeterSystem n).IsReduced word)
    (hz : (permutationCoxeterSystem n).BruhatLE z ((permutationCoxeterSystem n).wordProd word))
    (p : RichardsonCellRing k a z →ₐ[k] K)
    (hRead : IsUnit (deodharWordReadValue word ch (richardsonPointUpper a z p))) :
    ∃ f : DeodharTorusRing k a z →ₐ[k] K, f.comp (deodharWordTorusComorphism word z hred hz) =
        p := by
  let U := richardsonPointUpper a z p
  let H := richardsonPointFrame a z p
  have hU : U * permBlock (wordPerm word) = H := by
    rw [← wordProd_eq_wordPerm, richardsonPointUpper_mul_perm]
  have hLow : InLowerOrbit z (U * permBlock (wordPerm word)) := by
    rw [hU]
    exact (richardsonPointFrame_inRichardson a z p).2
  obtain ⟨q, b, hq, hb, hF⟩ := exists_deodharWordMatrix_of_readable hred hz
    (richardsonPointUpper_inUpperBorel a z p) hLow hRead
  let x : {x : Fin (paramCount a z) → K // ∀ i, IsUnit (x i)} := ⟨fun i => q i, fun i => hq i⟩
  let e := laurentTorusPointsEquiv (ι := Fin (paramCount a z)) k K
  let f := e.symm x
  have hE : (e f).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hChart : deodharWordMatrix word z (deodharTorusParams a z f) =
      deodharWordMatrix word z q := by
    apply deodharWordMatrix_congr hred hz
    intro j hj
    rw [deodharWord_omissionCount_eq hred hz] at hj
    exact (deodharTorusParams_apply a z f ⟨j, hj⟩).trans (congrFun hE ⟨j, hj⟩)
  have hFlag : matrixFlag (deodharWordMatrix word z q) (deodharWordMatrix_det_isUnit hred hz q) =
      matrixFlag H (richardsonPointFrame_det_isUnit a z p) := by
    apply (matrixFlag_eq_iff _ _ _ _).mpr
    have hG : H = deodharWordMatrix word z q * b := hU.symm.trans hF
    rw [hG, Matrix.nonsing_inv_mul_cancel_left _ _ (deodharWordMatrix_det_isUnit hred hz q)]
    exact hb.1
  refine ⟨f, richardsonPointFrame_flag_injective a z ?_⟩
  exact (deodharWordTorusComorphism_flag word z hred hz f).trans
      ((matrixFlag_congr' hChart).trans hFlag)

end

end Counting
