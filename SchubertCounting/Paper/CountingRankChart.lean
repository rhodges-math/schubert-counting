module

public import SchubertCounting.Paper.CountingIncidenceSchedule

/-!
# The rank-fourteen permutations and update order

The example uses the insertion charts of the two longest translates, at the common
lower fixed flag. The column steps are interleaved with the row steps in the displayed
appendix order, while preserving the order within each chart.
-/

@[expose] public section

namespace Counting.RankExample

/-- The first input permutation in the rank-fourteen example. -/
def exampleU : Equiv.Perm (Fin 14) :=
  ⟨![2, 8, 4, 1, 13, 3, 0, 12, 11, 10, 9, 7, 6, 5],
    ![6, 3, 0, 5, 2, 13, 12, 11, 1, 10, 9, 8, 7, 4], by decide, by decide⟩

/-- The second input permutation in the rank-fourteen example. -/
def exampleV : Equiv.Perm (Fin 14) :=
  ⟨![3, 1, 0, 7, 4, 2, 10, 9, 5, 6, 8, 11, 12, 13],
    ![2, 1, 5, 0, 4, 8, 9, 3, 10, 7, 6, 11, 12, 13], by decide, by decide⟩

/-- The output permutation in the rank-fourteen example. -/
def exampleW : Equiv.Perm (Fin 14) :=
  ⟨![12, 13, 2, 10, 11, 1, 8, 9, 0, 3, 4, 7, 6, 5],
    ![8, 5, 2, 9, 10, 13, 12, 11, 6, 7, 3, 4, 0, 1], by decide, by decide⟩

/-- The common lower fixed flag of the two insertion charts. -/
def exampleZ : Equiv.Perm (Fin 14) := Fin.revPerm * exampleW

/-- The left and right changes, interleaved in the appendix order. -/
def exampleSchedule : List (Incidence.Change 14) :=
  let left := chartSteps (Fin.revPerm * exampleU) exampleZ
  let right := chartSteps (Fin.revPerm * exampleV) exampleZ
  (right.take 10).flatMap Incidence.columnChanges ++
    left.flatMap Incidence.rowChanges ++ (right.drop 10).flatMap Incidence.columnChanges

/-- The two insertion charts supply sixteen and forty-four letters. -/
theorem example_chart_lengths :
    (chartSteps (Fin.revPerm * exampleU) exampleZ).length = 16 ∧
      (chartSteps (Fin.revPerm * exampleV) exampleZ).length = 44 := by
  decide +kernel

/-- Positions use the full lower triangle in row order. -/
def examplePositions : List (Fin 14 × Fin 14) :=
  (List.finRange 14).flatMap fun i =>
    (List.finRange 14).filterMap fun j => if j ≤ i then some (i, j) else none

/-- The initial source positions are the entries allowed by the lower fixed flag. -/
def exampleSources : List (Fin 14 × Fin 14) :=
  examplePositions.filter fun (i, j) => decide (exampleZ.symm i ≤ exampleZ.symm j)

end Counting.RankExample
