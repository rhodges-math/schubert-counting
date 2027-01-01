# Source scope and verification

This repository contains the 4194-module Lean library `SchubertCounting`, in 26 parts:

- 19 modules of `SchubertCounting/LinearProgramming/` (polynomial-time arithmetic on fixed-width
  integer words);
- 26 of `SchubertCounting/Encodings/` (binary encodings and their polynomial-time parsing);
- 15 of `SchubertCounting/RelativizedClasses/` (counting classes over polynomial time, and metric
  reductions);
- 156 of `SchubertCounting/Permanents/` (the parsimonious Cook–Levin theorem and counting problems
  around the permanent);
- 3 of `SchubertCounting/RationalRotations/` (unitary rotations with disk parameters);
- 319 of `SchubertCounting/FlagVarieties/` (flag schemes, Schubert cells and Schubert varieties);
- 49 of `SchubertCounting/Permutations/` (finitary permutations, words and inversion length);
- 65 of `SchubertCounting/SchubertPolynomials/` (divided differences and Schubert polynomials);
- 2 of `SchubertCounting/AnalyticNullSets/` (images of lower-dimensional sets under differentiable
  maps);
- 4 of `SchubertCounting/PolynomialSystems/` (square polynomial systems at simple roots);
- 178 of `SchubertCounting/SchubertIntersections/` (Schubert structure constants as generic
  intersection numbers);
- 6 of `SchubertCounting/CompactIncidence/` (unitary matrices built from disk rotations);
- 63 of `SchubertCounting/SchubertHardness/` (the hardness reduction from counting satisfying
  assignments);
- 46 of `SchubertCounting/BruhatIntervals/` (Coxeter systems, the Bruhat order and Demazure
  products);
- 492 of `SchubertCounting/ReductiveGroups/` (reductive groups, Borel subgroups and Bruhat cells);
- 156 of `SchubertCounting/GroupActions/` (varieties, group actions and orbits);
- 131 of `SchubertCounting/SchubertGeometry/` (the flag variety of a reductive group and its
  Schubert varieties);
- 40 of `SchubertCounting/Ellipsoid/` (the ellipsoid method over bounded rational polytopes);
- 21 of `SchubertCounting/FPLinearAlgebra/` (Gauss–Jordan elimination with polynomial-time codes);
- 14 of `SchubertCounting/FPPolynomials/` (polynomial arithmetic over a field with polynomial-time
  codes);
- 40 of `SchubertCounting/FPFields/` (finite fields and polynomial-time computation in them);
- 16 of `SchubertCounting/SeriesFields/` (iterated Puiseux series fields);
- 4 of `SchubertCounting/TorusEquations/` (monomial equations on a torus);
- 92 of `SchubertCounting/SkewFields/` (linear algebra over the free skew field and Malcev–Neumann
  series);
- 3 of `SchubertCounting/FreeField/` (division rings of twisted Hahn series);
- 2234 of `SchubertCounting/Paper/` (the paper).

The general libraries import only Mathlib, Tau Ceti, the vendored complexitylib and each other, as
recorded in `LIBRARY_MANIFEST.json`, and none imports `SchubertCounting/Paper/`. All local imports
are included. Every module is in the import closure of the audit module
`SchubertCounting.Paper.Audit` or of the entry point `SchubertCounting.Paper.Main`. The 228 vendored
complexitylib modules under `vendor/complexitylib/` are exactly those in that import closure.
Mathlib and Tau Ceti are pinned public Lake dependencies and are not included.

## Source preparation

`LOCAL_MODULES.json` records, for every module, the path and hash in this release.
`LIBRARY_MANIFEST.json` (in the repository root) records the version, folder and file hashes of
each general library, and `vendor/complexitylib/UPSTREAM_SOURCES.json` the upstream commit and
hash of each vendored file.

## Verification records

- `BUILD_CHECK.json`: the full build of this snapshot with `build.py`, in which every local module
  was compiled; the whole-environment axiom audit (the axioms reachable from all declarations of the
  `SchubertCounting` modules); and the Batteries linters over all of them.
- `ENDPOINT_AUDIT.txt`: the output of `SchubertCounting/Paper/Audit.lean`: the axioms of every
  declaration of the statement index.
- `DEPENDENCIES.json`: the pinned Lake packages.
- `LOCAL_MODULES.json`: the module inventory.
- `SOURCE_COMMIT.json`: the commit of the development tree.
