module

public import SchubertCounting.Paper.CountingDeodharTorusMap
public import SchubertCounting.Paper.CountingDeodharReadOpen

/-! # The torus map and polynomial readback on algebra points -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA FlagVarieties Matrix

noncomputable section

universe u
variable {n : ℕ} {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- A normalized first frame at an algebra point of the Richardson equalizer. -/
def richardsonPointFrame (a z : Equiv.Perm (Fin n))
    (p : RichardsonCellRing k a z →ₐ[k] A) : Mat A :=
  richardsonCellFirst a z (richardsonCellAlgebraPoints a z p).val

/-- The frame of a point of the Richardson stratum is invertible. -/
theorem richardsonPointFrame_det_isUnit (a z : Equiv.Perm (Fin n))
    (p : RichardsonCellRing k a z →ₐ[k] A) : IsUnit (richardsonPointFrame a z p).det :=
  richardsonCellFirst_det_isUnit a z _

/-- The frame of a point of the Richardson stratum lies in the Richardson stratum. -/
theorem richardsonPointFrame_inRichardson (a z : Equiv.Perm (Fin n))
    (p : RichardsonCellRing k a z →ₐ[k] A) : InRichardson a z (richardsonPointFrame a z p) :=
  richardsonCellFirst_inRichardson a z _ (richardsonCellAlgebraPoints a z p).property

/-- The frame of a point commutes with base change. -/
theorem richardsonPointFrame_map (a z : Equiv.Perm (Fin n))
    (p : RichardsonCellRing k a z →ₐ[k] A) (f : A →ₐ[k] B) :
    (richardsonPointFrame a z p).map f.toRingHom = richardsonPointFrame a z (f.comp p) := by
  unfold richardsonPointFrame
  rw [richardsonCellFirst_map]
  rfl

/-- A point of the Richardson stratum is determined by the flag of its frame. -/
theorem richardsonPointFrame_flag_injective (a z : Equiv.Perm (Fin n)) :
    Function.Injective (fun p : RichardsonCellRing k a z →ₐ[k] A =>
      matrixFlag (richardsonPointFrame a z p) (richardsonPointFrame_det_isUnit a z p)) :=
  (richardsonCellPoint_firstFlag_injective a z).comp (richardsonCellAlgebraPoints a z).injective

/-- A selection of the observations and both directions of chart readback over a coefficient
ring. -/
structure DeodharReadback (A : Type u) [CommRing A] (a z : Equiv.Perm (Fin n)) where
  /-- The pair of observations that reads each chart parameter. -/
  observationData : Fin (paramCount a z) → ObsData n × ObsData n
  forward : ∀ q : ℕ → A, (∀ i, IsUnit (q i)) → ∀ b : Mat A, InUpperBorel b →
    ∀ i, ReadsParam (observationData i) (chartMatrix a z q * b) (q i)
  backward : ∀ H : Mat A, InRichardson a z H → (∀ i, IsReadable (observationData i) H) →
    ∃ (q : ℕ → A) (b : Mat A), (∀ i, IsUnit (q i)) ∧ InUpperBorel b ∧
      H = chartMatrix a z q * b ∧ ∀ i, ReadsParam (observationData i) H (q i)

/-- The insertion-word readback theorem supplies a choice of observations. -/
theorem nonempty_deodharReadback (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a) : Nonempty (DeodharReadback A a z) := by
  obtain ⟨O, hF, hB⟩ := chartMatrix_coords (Q := A) hz
  exact ⟨⟨O, hF, hB⟩⟩

/-- At a torus point the normalized frame is readable, and the reading is its original
parameter tuple. -/
theorem DeodharReadback.read_torusPoint {a z : Equiv.Perm (Fin n)} (D : DeodharReadback A a z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (f : DeodharTorusRing k a z →ₐ[k] A) :
    let H := richardsonPointFrame a z (f.comp (deodharTorusComorphism k a z hz))
    IsUnit (deodharReadValue D.observationData H) ∧
      ∀ j, deodharReadParam D.observationData H j = (laurentTorusPointsEquiv k A f).val j := by
  let q := deodharTorusParams a z f
  let H := richardsonPointFrame a z (f.comp (deodharTorusComorphism k a z hz))
  have hq := deodharTorusParams_isUnit a z f
  obtain ⟨b, hb, hH⟩ := upperBorel_change_of_matrixFlag_eq
    (Incidence.chartMatrix_det_isUnit hz q) (richardsonPointFrame_det_isUnit a z _)
    (deodharTorusComorphism_flag a z hz f).symm
  have hReads (j : Fin (paramCount a z)) : ReadsParam (D.observationData j) H (q j) := by
    change H = chartMatrix a z q * b at hH
    rw [hH]
    exact D.forward q hq b hb j
  exact ⟨isUnit_deodharReadValue_of_readsParam D.observationData H (fun j => q j)
    (fun j => hq j) hReads, fun j => ((hReads j).2.symm).trans (deodharTorusParams_apply a z f j)⟩

/-- Every readable point of the equalizer is in the image of the torus,
with the same normalized ordinary and opposite frames. -/
theorem DeodharReadback.exists_torusPoint {a z : Equiv.Perm (Fin n)} (D : DeodharReadback A a z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (p : RichardsonCellRing k a z →ₐ[k] A)
    (hRead : IsUnit (deodharReadValue D.observationData (richardsonPointFrame a z p))) :
    ∃ f : DeodharTorusRing k a z →ₐ[k] A, f.comp (deodharTorusComorphism k a z hz) = p := by
  let H := richardsonPointFrame a z p
  obtain ⟨q, b, hq, hb, hH, -⟩ := D.backward H (richardsonPointFrame_inRichardson a z p)
    (fun j => ((isUnit_deodharReadValue_iff D.observationData H).mp hRead j).1)
  let x : {x : Fin (paramCount a z) → A // ∀ i, IsUnit (x i)} := ⟨fun i => q i, fun i => hq i⟩
  let e := laurentTorusPointsEquiv (ι := Fin (paramCount a z)) k A
  let f := e.symm x
  have hE : (e f).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hChart : chartMatrix a z (deodharTorusParams a z f) = chartMatrix a z q := by
    apply chartMatrix_congr' hz
    intro j hj
    exact (deodharTorusParams_apply a z f ⟨j, hj⟩).trans (congrFun hE ⟨j, hj⟩)
  have hP : matrixFlag (chartMatrix a z q) (Incidence.chartMatrix_det_isUnit hz q) =
      matrixFlag H (richardsonPointFrame_det_isUnit a z p) := by
    apply (matrixFlag_eq_iff _ _ _ _).mpr
    rw [hH, Matrix.nonsing_inv_mul_cancel_left _ _ (Incidence.chartMatrix_det_isUnit hz q)]
    exact hb.1
  refine ⟨f, richardsonPointFrame_flag_injective a z ?_⟩
  exact (deodharTorusComorphism_flag a z hz f).trans ((matrixFlag_congr' hChart).trans hP)

end

end Counting
