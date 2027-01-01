module

public import SchubertCounting.Paper.CountingIncidenceUniversalPair
public import SchubertCounting.Paper.CountingIncidencePairFrame

/-! # The incidence fibre morphism to the normalized Richardson pair scheme -/

@[expose] public section

namespace Counting.Incidence

open AlgebraicGeometry CategoryTheory FlagVarieties Matrix BruhatIntervals.TypeA
open scoped Matrix

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

/-- The first chart flag of the universal incidence pair factors through the normalized
Richardson pair scheme. -/
abbrev chartIncidenceFactorPoint (u v w : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K)
    (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v)) :=
  let d := chartIncidenceUniversalPair (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T
    hz hz' hT ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  let q := chartIncidenceCoordinate (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T
  let x := xPart (paramCount (Fin.revPerm * u) (Fin.revPerm * w)) q
  let y := yPart (paramCount (Fin.revPerm * u) (Fin.revPerm * w)) q
  ringPairFlag_factors u v w T hU
    (chartMatrix (Fin.revPerm * u) (Fin.revPerm * w) x)
    (chartMatrix (Fin.revPerm * v) (Fin.revPerm * w) y) d.transition (chartMatrix_det_isUnit hz x)
    (inRichardson_chartMatrix hz d.first_unit)
    (inUpperOrbit_chartMatrix (Fin.revPerm * v) (Fin.revPerm * w) d.second_unit)
    d.upper d.eq_transition

/-- The incidence fibre maps to the normalized pair scheme by the first chart flag. -/
def chartIncidenceToRichardson (u v w : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K)
    (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v)) :=
  (chartIncidenceFactorPoint u v w T hT hU hz hz').choose

/-- The composition with the closed immersion into the flag scheme is the
first universal chart flag. -/
theorem chartIncidenceToRichardson_subschemeι (u v w : Equiv.Perm (Fin n))
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v)) :
    chartIncidenceToRichardson u v w T hT hU hz hz' ≫ (richardsonPairIdeal u v w T hU).subschemeι =
      FlagScheme.ofRingFlag K
        (matrixFlag
          (chartMatrix (Fin.revPerm * u) (Fin.revPerm * w)
            (xPart (paramCount (Fin.revPerm * u) (Fin.revPerm * w))
              (chartIncidenceCoordinate (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T)))
          (chartMatrix_det_isUnit hz _)) :=
  (chartIncidenceFactorPoint u v w T hT hU hz hz').choose_spec

/-- The incidence fibre map respects the coefficient field. -/
theorem chartIncidenceToRichardson_toSpec (u v w : Equiv.Perm (Fin n))
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v)) :
    chartIncidenceToRichardson u v w T hT hU hz hz' ≫
        (richardsonPairIdeal u v w T hU).subschemeι ≫ FlagScheme.toSpec K n =
      Spec.map (CommRingCat.ofHom (algebraMap K
        (ChartIncidenceAlgebra (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T))) :=
  let x := xPart (paramCount (Fin.revPerm * u) (Fin.revPerm * w))
    (chartIncidenceCoordinate (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T)
  let P :=
      matrixFlag (chartMatrix (Fin.revPerm * u) (Fin.revPerm * w) x) (chartMatrix_det_isUnit hz x)
  let h := (chartIncidenceFactorPoint u v w T hT hU hz hz').choose_spec
  let f := chartIncidenceToRichardson u v w T hT hU hz hz'
  let J := richardsonPairIdeal u v w T hU
  (Category.assoc f J.subschemeι (FlagScheme.toSpec K n)).symm.trans
    ((congrArg (fun f : Spec (.of (ChartIncidenceAlgebra (Fin.revPerm * u) (Fin.revPerm * v)
      (Fin.revPerm * w) T)) ⟶ FlagScheme K n => f ≫ FlagScheme.toSpec K n) h).trans
      (FlagScheme.ofRingFlag_toSpec P))

end

end Counting.Incidence
