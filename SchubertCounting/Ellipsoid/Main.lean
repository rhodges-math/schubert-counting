module

public import SchubertCounting.Ellipsoid.Basic
public import SchubertCounting.Ellipsoid.CentralCut
public import SchubertCounting.Ellipsoid.Rounding
public import SchubertCounting.Ellipsoid.DetBound
public import SchubertCounting.Ellipsoid.Step
public import SchubertCounting.Ellipsoid.Polyhedron
public import SchubertCounting.Ellipsoid.Vertices
public import SchubertCounting.Ellipsoid.Simplex
public import SchubertCounting.Ellipsoid.Lex
public import SchubertCounting.Ellipsoid.Recover
public import SchubertCounting.Ellipsoid.Run
public import SchubertCounting.Ellipsoid.RunFinal
public import SchubertCounting.Ellipsoid.Params
public import SchubertCounting.Ellipsoid.Optimum
public import SchubertCounting.Ellipsoid.Dyadic
public import SchubertCounting.Ellipsoid.DyadicRun
public import SchubertCounting.Ellipsoid.Euclid
public import SchubertCounting.Ellipsoid.EuclidConv
public import SchubertCounting.Ellipsoid.EuclidSelect
public import SchubertCounting.Ellipsoid.Budget
public import SchubertCounting.Ellipsoid.BudgetSteps
public import SchubertCounting.Ellipsoid.DyadicOpt
public import SchubertCounting.Ellipsoid.RunSize
public import SchubertCounting.Ellipsoid.DyadicSize
public import SchubertCounting.Ellipsoid.WordSem
public import SchubertCounting.Ellipsoid.WordSqrt
public import SchubertCounting.Ellipsoid.WordStep
public import SchubertCounting.Ellipsoid.WordStepEq
public import SchubertCounting.Ellipsoid.WordEuclid
public import SchubertCounting.Ellipsoid.VecLoop
public import SchubertCounting.Ellipsoid.EllStr
public import SchubertCounting.Ellipsoid.EllStrFP
public import SchubertCounting.Ellipsoid.EllStrSem
public import SchubertCounting.Ellipsoid.EllStrStep
public import SchubertCounting.Ellipsoid.EllRun
public import SchubertCounting.Ellipsoid.EllRunEq
public import SchubertCounting.Ellipsoid.StrEuclid
public import SchubertCounting.Ellipsoid.EllOpt
public import SchubertCounting.Ellipsoid.EllOptSpec

/-!
# The ellipsoid method

Strong separation gives strong optimization for bounded full-dimensional well-described
polyhedra (Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Theorem 6.4.9, in the case used here).

* `Ellipsoid.Basic`: ellipsoids of positive semidefinite forms.
* `Ellipsoid.CentralCut`: the exact central-cut step and its determinant.
* `Ellipsoid.Rounding`: estimates for rounded forms and centres.
* `Ellipsoid.DetBound`: ellipsoids containing a simplex have large determinant.
* `Ellipsoid.Step`: one rounded step.
* `Ellipsoid.Polyhedron`, `Ellipsoid.Vertices`, `Ellipsoid.Simplex`: vertices of rational
  polyhedra, Krein–Milman, sharpness, large simplices.
* `Ellipsoid.Lex`: a unique optimal vertex by lexicographic perturbation.
* `Ellipsoid.Recover`: exact rounding by continued-fraction convergents.
* `Ellipsoid.Run`, `Ellipsoid.RunFinal`, `Ellipsoid.Params`: runs of the sliding-objective
  method, their invariants, and their parameters.
* `Ellipsoid.Optimum`: the exact optimum from a long run.
* `Ellipsoid.Dyadic`, `Ellipsoid.DyadicRun`: the run on dyadic states with integer arithmetic
  and an integer separation oracle.
* `Ellipsoid.Euclid`, `Ellipsoid.EuclidConv`, `Ellipsoid.EuclidSelect`: convergents by the
  Euclidean algorithm and the selection of the optimal vertex.
* `Ellipsoid.Budget`, `Ellipsoid.BudgetSteps`: the number of steps and the precision.
* `Ellipsoid.DyadicOpt`: correctness of the integer algorithm.
* `Ellipsoid.RunSize`, `Ellipsoid.DyadicSize`: sizes of the numbers along the run.
* `Ellipsoid.WordSem`, `Ellipsoid.WordSqrt`: division, comparison and square roots of words.
* `Ellipsoid.WordStep`, `Ellipsoid.WordStepEq`, `Ellipsoid.WordEuclid`: the integer algorithm
  with word operations, equal to it for numbers that fit.
* `Ellipsoid.VecLoop`: loops on stored integer vectors.
* `Ellipsoid.EllStr`, `Ellipsoid.EllStrFP`, `Ellipsoid.EllStrSem`, `Ellipsoid.EllStrStep`,
  `Ellipsoid.EllRun`, `Ellipsoid.EllRunEq`: the run on strings, in polynomial time.
* `Ellipsoid.StrEuclid`: the selection of convergents on strings.
* `Ellipsoid.EllOpt`: the optimization algorithm with a strong separation oracle on strings, in
  polynomial time (`Ellipsoid.EllData.PolyTime.ellOpt`).
* `Ellipsoid.EllOptSpec`: separation answers at the dyadic points of a polyhedron with nonempty
  interior (`Ellipsoid.EllData.exists_sepAnswer`).
-/

@[expose] public section
