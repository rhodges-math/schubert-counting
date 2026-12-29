import SchubertCounting.Ellipsoid.Basic
import SchubertCounting.Ellipsoid.CentralCut
import SchubertCounting.Ellipsoid.Rounding
import SchubertCounting.Ellipsoid.DetBound
import SchubertCounting.Ellipsoid.Step
import SchubertCounting.Ellipsoid.Polyhedron
import SchubertCounting.Ellipsoid.Vertices
import SchubertCounting.Ellipsoid.Simplex
import SchubertCounting.Ellipsoid.Lex
import SchubertCounting.Ellipsoid.Recover
import SchubertCounting.Ellipsoid.Run
import SchubertCounting.Ellipsoid.RunFinal
import SchubertCounting.Ellipsoid.Params
import SchubertCounting.Ellipsoid.Optimum
import SchubertCounting.Ellipsoid.Dyadic
import SchubertCounting.Ellipsoid.DyadicRun
import SchubertCounting.Ellipsoid.Euclid
import SchubertCounting.Ellipsoid.EuclidConv
import SchubertCounting.Ellipsoid.EuclidSelect
import SchubertCounting.Ellipsoid.Budget
import SchubertCounting.Ellipsoid.BudgetSteps
import SchubertCounting.Ellipsoid.DyadicOpt
import SchubertCounting.Ellipsoid.RunSize
import SchubertCounting.Ellipsoid.DyadicSize
import SchubertCounting.Ellipsoid.WordSem
import SchubertCounting.Ellipsoid.WordSqrt
import SchubertCounting.Ellipsoid.WordStep
import SchubertCounting.Ellipsoid.WordStepEq
import SchubertCounting.Ellipsoid.WordEuclid
import SchubertCounting.Ellipsoid.VecLoop
import SchubertCounting.Ellipsoid.EllStr
import SchubertCounting.Ellipsoid.EllStrFP
import SchubertCounting.Ellipsoid.EllStrSem
import SchubertCounting.Ellipsoid.EllStrStep
import SchubertCounting.Ellipsoid.EllRun
import SchubertCounting.Ellipsoid.EllRunEq
import SchubertCounting.Ellipsoid.StrEuclid
import SchubertCounting.Ellipsoid.EllOpt
import SchubertCounting.Ellipsoid.EllOptSpec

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
