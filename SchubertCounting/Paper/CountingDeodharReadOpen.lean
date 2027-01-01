module

public import SchubertCounting.Paper.CountingChartsUniform
public import SchubertCounting.Paper.CountingChartsOpenPoly

/-! # Ring-valued principal opens for Deodhar readback -/

@[expose] public section

namespace Counting

open Matrix

noncomputable section

variable {n d : ℕ} {A B : Type*} [CommRing A] [CommRing B]

local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The numerator of an observation: the entry of the prefix columns times the adjugate of the
prefix square. -/
def observationNumerator (O : ObsData n) (H : Mat A) : A :=
  (prefixCols H O.l O.hl * (prefixSquare H O.l O.hl O.R).adjugate) O.row O.col

private theorem observation_eq_detInverse_mul_num (O : ObsData n) (H : Mat A) :
    observation O H = Ring.inverse (prefixSquare H O.l O.hl O.R).det *
        observationNumerator O H := by
  rw [observationNumerator, observation, prefixSolve, ← Matrix.nonsing_inv_eq_ringInverse,
    Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

private theorem isUnit_ringInverse {x : A} (hx : IsUnit x) : IsUnit (Ring.inverse x) := by
  rw [Ring.inverse_of_isUnit hx]
  exact (hx.unit⁻¹).isUnit

/-- The determinant of the prefix square times the numerator of the observation. -/
def deodharObsValue (O : ObsData n) (H : Mat A) : A :=
  (prefixSquare H O.l O.hl O.R).det * observationNumerator O H

private theorem isUnit_deodharObsValue_iff (O : ObsData n) (H : Mat A) :
    IsUnit (deodharObsValue O H) ↔
      IsUnit (prefixSquare H O.l O.hl O.R) ∧ IsUnit (observation O H) := by
  rw [deodharObsValue, IsUnit.mul_iff, Matrix.isUnit_iff_isUnit_det,
      observation_eq_detInverse_mul_num]
  constructor
  · exact fun h => ⟨h.1, (isUnit_ringInverse h.1).mul h.2⟩
  · exact fun h => ⟨h.1, isUnit_of_mul_isUnit_right h.2⟩

private theorem deodharObsValue_map (f : A →+* B) (O : ObsData n) (H : Mat A) :
    f (deodharObsValue O H) = deodharObsValue O (H.map f) := by
  have hS : (prefixSquare H O.l O.hl O.R).map f = prefixSquare (H.map f) O.l O.hl O.R := rfl
  have hC : (prefixCols H O.l O.hl).map f = prefixCols (H.map f) O.l O.hl := rfl
  have hD : f (prefixSquare H O.l O.hl O.R).det = (prefixSquare (H.map f) O.l O.hl O.R).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det hS
  have hN : f (observationNumerator O H) = observationNumerator O (H.map f) := by
    change ((prefixCols H O.l O.hl * (prefixSquare H O.l O.hl O.R).adjugate).map f) O.row O.col = _
    rw [Matrix.map_mul, hC]
    change (prefixCols (H.map f) O.l O.hl * f.mapMatrix (prefixSquare H O.l O.hl O.R).adjugate)
      O.row O.col = _
    rw [RingHom.map_adjugate]
    exact congrArg (fun S => (prefixCols (H.map f) O.l O.hl * S.adjugate) O.row O.col) hS
  rw [deodharObsValue, map_mul, hD, hN]
  rfl

/-- The regular function whose invertibility permits both observations of every
parameter to be read as units. -/
def deodharReadValue (O : Fin d → ObsData n × ObsData n) (H : Mat A) : A :=
  ∏ i, deodharObsValue (O i).1 H * deodharObsValue (O i).2 H

/-- The readback value commutes with ring homomorphisms. -/
theorem deodharReadValue_map (f : A →+* B) (O : Fin d → ObsData n × ObsData n) (H : Mat A) :
    f (deodharReadValue O H) = deodharReadValue O (H.map f) := by
  simp only [deodharReadValue, map_prod, map_mul, deodharObsValue_map]

/-- The readback value is a unit exactly when every selected observation is readable with invertible
numerator. -/
theorem isUnit_deodharReadValue_iff (O : Fin d → ObsData n × ObsData n) (H : Mat A) :
    IsUnit (deodharReadValue O H) ↔ ∀ i, IsReadable (O i) H ∧ IsUnit (observation (O i).2 H) := by
  simp only [deodharReadValue, IsUnit.prod_univ_iff, IsUnit.mul_iff, isUnit_deodharObsValue_iff,
      IsReadable]
  constructor
  · exact fun h i => ⟨⟨(h i).1.1, (h i).2.1, (h i).1.2⟩, (h i).2.2⟩
  · exact fun h i => ⟨⟨(h i).1.1, (h i).1.2.2⟩, (h i).1.2.1, (h i).2⟩

/-- At a point of the chart the readback function is invertible. -/
theorem isUnit_deodharReadValue_of_readsParam (O : Fin d → ObsData n × ObsData n) (H : Mat A)
    (q : Fin d → A) (hq : ∀ i, IsUnit (q i)) (h : ∀ i, ReadsParam (O i) H (q i)) :
    IsUnit (deodharReadValue O H) :=
  (isUnit_deodharReadValue_iff O H).mpr fun i =>
    ⟨(h i).1, isUnit_of_mul_isUnit_right ((h i).2 ▸ hq i)⟩

/-- Readback of the unit coordinates on the principal open. -/
def deodharReadParam (O : Fin d → ObsData n × ObsData n) (H : Mat A) (i : Fin d) : A :=
  Ring.inverse (observation (O i).1 H) * observation (O i).2 H

/-- The read parameters are units when the readback value is a unit. -/
theorem deodharReadParam_isUnit (O : Fin d → ObsData n × ObsData n) (H : Mat A)
    (h : IsUnit (deodharReadValue O H)) (i : Fin d) : IsUnit (deodharReadParam O H i) :=
  let hi := (isUnit_deodharReadValue_iff O H).mp h i
  (isUnit_ringInverse hi.1.2.2).mul hi.2

/-- The read parameters commute with ring homomorphisms when the readback value is a unit. -/
theorem deodharReadParam_map (f : A →+* B) (O : Fin d → ObsData n × ObsData n) (H : Mat A)
    (h : IsUnit (deodharReadValue O H)) (i : Fin d) :
    f (deodharReadParam O H i) = deodharReadParam O (H.map f) i := by
  have hi := (isUnit_deodharReadValue_iff O H).mp h i
  rw [deodharReadParam, deodharReadParam, map_mul, map_ringInverse f hi.1.2.2,
    observation_map f (O i).1 hi.1.1, observation_map f (O i).2 hi.1.2.1]

end

end Counting
