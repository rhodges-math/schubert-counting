module

public import SchubertCounting.Paper.CountingFoldedTupleData
public import SchubertCounting.Paper.CountingFoldedScalar
public import SchubertCounting.Paper.CountingUniversalTupleReflect

/-! # The computed binary tuple has the uniform fixed-substitution guarantee -/

@[expose] public section

namespace Counting.FoldedTupleShape

open Matrix Module SkewFields

noncomputable section

variable {R : FoldedTupleShape} {z : List Bool}

local notation "k" => R.base.code.K z
local notation "K" => R.working.code.K z
local notation "L" => R.conjugate.code.K z
local notation "M" => R.wrap.code.K z

namespace TupleData

variable (w : R.TupleData z)

/-- The coded homogeneous tuple is the exact wrapped substitution. -/
theorem homogeneous_enc :
    letI := w.KL
    letI := w.KM
    letI := w.LM
    R.homogeneousCode z =
      FPNormRank.subCode R.wrap.code z (R.letters z) (w.square.m + 1) w.square.homogeneous := by
  let _ := w.KL
  let _ := w.KM
  let _ := w.LM
  let _ := w.towerKLM
  let T := w.square
  have hOrder : T.b + (R.letters z + 1) * (T.m + 1) ≤ orderOf (algebraMap K M T.γ) :=
    T.order_bound.trans_eq
      (orderOf_injective (algebraMap K M).toMonoidHom (algebraMap K M).injective T.γ).symm
  unfold homogeneousCode
  rw [w.gamma_enc, w.alpha_enc, w.beta_enc, ← w.cycle_eq, ← w.inputs_eq]
  have he := foldedHomogeneousCode_enc R.wrap.code T.τ (algebraMap K M T.γ)
    (algebraMap L M T.α) T.β (R.tauCode z) w.tau_enc hOrder T.distinct_α_in_wrap
  rw [he]
  apply congrArg (FPNormRank.subCode R.wrap.code z (R.letters z) (T.m + 1))
  exact funext fun i => Matrix.ext fun p q => (T.homogeneous_over_wrap i p q).symm

/-- The dehomogenized code is the computed affine tuple over the wrap field. -/
theorem affine_enc (hs : 0 < R.sizeBound z) :
    letI := w.KL
    letI := w.KM
    letI := w.LM
    R.affineCode z =
      FPNormRank.subCode R.wrap.code z (R.active z) (w.square.m + 1) w.square.affine := by
  let _ := w.KL
  let _ := w.KM
  let _ := w.LM
  let _ := w.towerKLM
  unfold affineCode
  rw [w.homogeneous_enc, ← w.cycle_eq]
  exact foldedDehomCode_enc R.wrap.code w.square.homogeneous (w.square.homogenizer_isUnit hs)

/-- The completed code exactly represents the affine tuple descended in the coded basis. -/
theorem tuple_enc (hs : 0 < R.sizeBound z) :
    letI := w.KL
    letI := w.KM
    letI := w.LM
    letI := w.kM
    R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z)
      ((w.square.m + 1) * R.totalDegree z)
        (fun i => regularSubMatrix w.basis (w.square.affine i)) := by
  let _ := w.KL
  let _ := w.KM
  let _ := w.LM
  let _ := w.kM
  unfold tupleCode
  rw [w.affine_enc hs, ← w.cycle_eq]
  exact R.base.regularTuple_enc R.wrap w.basis w.basis_enc w.coeff_enc w.square.affine

end TupleData

variable (R)

/-- The base field and the output code agree with the regular representation of the exact
folded tuple. It works for every pencil within the size bound and any inactive letter count. -/
theorem tupleCode_preservesFullness (z : List Bool) (hv : R.base.Valid z)
    (hs : 0 < R.sizeBound z) :
    ∃ alg : Algebra (R.base.code.K z) (R.working.code.K z),
      letI := alg
      ∃ (h : ℕ) (Y : Fin (R.active z) → Matrix (Fin h) (Fin h) (R.base.code.K z)),
        h = R.tupleSize z ∧ R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z) h Y ∧
        (∀ r, FixedJoin.PreservesFullness (RingHom.id (SkewD (R.base.code.K z) r))
          (fun i => (optLetter Y i).map (constD (R.base.code.K z) r)) (R.sizeBound z)) ∧
        ∀ (r a : ℕ), a ≤ R.sizeBound z →
          ∀ C : Option (Fin (R.active z)) → Matrix (Fin a) (Fin a) (SkewD (R.base.code.K z) r),
            ¬ IsUnit (tensMat C (optLetter Y)) →
            ∃ U : Submodule (SkewD (R.working.code.K z) r)ᵐᵒᵖ
                (Fin a → SkewD (R.working.code.K z) r),
              finrank (SkewD (R.working.code.K z) r)ᵐᵒᵖ
                (imgSum (extC (R.working.code.K z) C) U) <
                finrank (SkewD (R.working.code.K z) r)ᵐᵒᵖ U := by
  obtain ⟨w⟩ := R.tupleData_exists z hv hs
  let _ := w.kK
  let _ := w.KL
  let _ := w.KM
  let _ := w.LM
  let _ := w.kM
  let _ := w.towerKLM
  let _ := w.towerkKM
  let _ : FiniteDimensional (R.base.code.K z) (R.wrap.code.K z) := Module.Finite.of_basis w.basis
  let T := w.square
  let Y (i : Fin (R.active z)) := regularSubMatrix w.basis (T.affine i)
  have hj : (T.m + 1) * R.totalDegree z = R.tupleSize z :=
    congrArg (fun n => n * R.totalDegree z) w.cycle_eq
  refine ⟨w.kK, _, Y, hj, w.tuple_enc hs, ?_, ?_⟩
  · exact fun r => T.regular_preservesFullness_basis (r := r) hs w.basis
  · intro r a ha X hSing
    by_contra! hU
    have hFull := T.affine_full_skew hs ha (extC (R.working.code.K z) X) hU
    rw [secondMat_eq_tensMat, extC_extC] at hFull
    rw [← secondMat_eq_tensMat] at hFull
    exact hSing (letterAffine_regular w.basis X T.affine hFull)

/-- With ordinary coefficients the computed tuple has the same uniform certificate. -/
theorem tupleCode_ordinary_fullness (z : List Bool) (hv : R.base.Valid z)
    (hs : 0 < R.sizeBound z) :
    ∃ (h : ℕ) (Y : Fin (R.active z) → Matrix (Fin h) (Fin h) (R.base.code.K z)),
      h = R.tupleSize z ∧ R.tupleCode z = FPNormRank.subCode R.base.code z (R.active z) h Y ∧
      FixedJoin.PreservesFullness (RingHom.id (R.base.code.K z)) (optLetter Y) (R.sizeBound z) := by
  obtain ⟨_, h, Y, hh, hEnc, hY, _⟩ := R.tupleCode_preservesFullness z hv hs
  exact ⟨h, Y, hh, hEnc, foldedPreservesFullness_of_map (constD (R.base.code.K z) 0)
    (optLetter Y) (hY 0)⟩

end
end Counting.FoldedTupleShape
