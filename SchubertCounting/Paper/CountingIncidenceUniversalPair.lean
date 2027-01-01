module

public import SchubertCounting.Paper.CountingIncidenceFiberScheme
public import SchubertCounting.Paper.CountingIndependenceMap

/-! # The universal incidence tuple gives two frames and their Borel transition -/

@[expose] public section

namespace Counting.Incidence

open Matrix BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} {K : Type} [Field K]
variable (a a' z : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K)

local notation "Alg" => ChartIncidenceAlgebra a a' z T
local notation "q" => chartIncidenceCoordinate a a' z T
local notation "x" => xPart (paramCount a z) q
local notation "y" => yPart (paramCount a z) q

/-- The universal incidence tuples have unit entries and the two universal
frames are related by an upper Borel matrix. -/
structure ChartIncidenceUniversalPair where
  first_unit : ∀ j, IsUnit (x j)
  second_unit : ∀ j, IsUnit (y j)
  /-- The upper Borel matrix relating the two universal frames. -/
  transition : Matrix (Fin n) (Fin n) Alg
  upper : InUpperBorel transition
  eq_transition : T.map (algebraMap K Alg) * chartMatrix a' z y = chartMatrix a z x * transition

/-- Obtain the universal ring-valued pair directly from the incidence equations. -/
def chartIncidenceUniversalPair
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (hT : IsLowerTri T)
    (hU : IsUnit T.det) : ChartIncidenceUniversalPair a a' z T := by
  let p := chartIncidenceAlgebraPoints (k := K) (S := Alg) a a' z T (AlgHom.id K Alg)
  have hp : p.val = q :=
    funext (chartIncidenceAlgebraPoints_coordinate a a' z T (AlgHom.id K Alg))
  have hPoints := p.property
  rw [hp] at hPoints
  obtain ⟨hu, he⟩ := hPoints
  have hx : ∀ j, IsUnit (x j) := by
    intro j
    unfold xPart
    split_ifs
    · exact hu _
    · exact isUnit_one
  have hy : ∀ j, IsUnit (y j) := by
    intro j
    unfold yPart
    split_ifs
    · exact hu _
    · exact isUnit_one
  let T' := T.map (algebraMap K Alg)
  have hT' : IsLowerTri T' := isLowerTri_map_hom (algebraMap K Alg) hT
  have hU' : IsUnit T'.det := by
    have hDet : T'.det = algebraMap K Alg T.det := (RingHom.map_det (algebraMap K Alg) T).symm
    rw [hDet]
    exact hU.map (algebraMap K Alg)
  let H := (chartIncidence_forbidden_iff_borel a a' z hz hz' T' hT' hU' q).mp he
  exact ⟨hx, hy, H.choose, H.choose_spec.1, H.choose_spec.2⟩

end

end Counting.Incidence
