module

public import SchubertCounting.Paper.CountingCoeffPathProjection
public import SchubertCounting.Paper.CountingCoeffCompressTruncPaths

/-!
# Path maps for restriction followed by quotient

A source path column lifts to the reachable restriction and projects to the
reduced source. A target path row restricts to the reachable target and factors
through the reduced target. These maps transfer linear relations between paths.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

variable {E F α : Type*} [DivisionRing E] {s n : ℕ}

/-- A path column for the given input. -/
def CoeffPathIndex.column (q : CoeffPathIndex F α) (C : F → Matrix (Fin s) (Fin s) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (v : Fin s → E) : Fin s → E :=
  affinePath C A q.first q.joins q.last *ᵥ v

/-- A path row for the given output. -/
def CoeffPathIndex.row (q : CoeffPathIndex F α) (C : F → Matrix (Fin s) (Fin s) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (u : Fin s → E) : Fin s → E :=
  u ᵥ* affinePath C A q.first q.joins q.last

/-- The maps through the reachable restriction that relate the original and
reduced path columns and rows. -/
structure AffinePathMaps
    (C : F → Matrix (Fin s) (Fin s) E) (D : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin s × α) (Fin s × α) E) (B : Matrix (Fin n × α) (Fin n × α) E)
    (u v : Fin s → E) (u' v' : Fin n → E) where
  /-- The dimension of the reachable restriction. -/
  states : ℕ
  /-- The inclusion of the restriction into the original input space. -/
  sourceIncl : Matrix (Fin s) (Fin states) E
  /-- The map from the original output space to the restriction. -/
  targetIncl : Matrix (Fin s) (Fin states) E
  /-- The projection of the restriction onto the reduced input space. -/
  sourceProj : Matrix (Fin n) (Fin states) E
  /-- The map from the reduced output space to the restriction. -/
  targetProj : Matrix (Fin n) (Fin states) E
  source_injective : ∀ x, sourceIncl *ᵥ x = 0 → x = 0
  target_surjective : Function.Surjective (mulVecRight targetProj)
  /-- The path column of each path index in the restriction. -/
  column : CoeffPathIndex F α → Fin states → E
  /-- The path row of each path index in the restriction. -/
  row : CoeffPathIndex F α → Fin states → E
  orig_column : ∀ p, sourceIncl *ᵥ column p = p.column C A v
  red_column : ∀ p, sourceProj *ᵥ column p = p.column D B v'
  orig_row : ∀ p, p.row C A u ᵥ* targetIncl = row p
  red_row : ∀ p, p.row D B u' ᵥ* targetProj = row p

variable {k ι : Type*} [Field k] [Algebra k E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {h : ℕ}

local notation "S" => MNSeries (CostGroup ι 0) E
local notation "coeffC" => (MNSeries.C : E →+* S)

end Counting
