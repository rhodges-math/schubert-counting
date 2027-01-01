# Third-party material

The 228 Lean files under [vendor/complexitylib/](vendor/complexitylib) are sources of
complexitylib, four of them edited; the two files `QuantumSeries.lean` and `QuantumMatrices.lean`
under [SchubertCounting/FreeField/](SchubertCounting/FreeField) are adapted from OpenAI's Lean
sources; and `GeneralLinearRawLaws.lean` under
[SchubertCounting/FlagVarieties/](SchubertCounting/FlagVarieties) is adapted from Tau Ceti. All are
under the same license as this repository. All other Lean sources under `SchubertCounting/` are by
the author of this repository and under its license.

## Vendored files

### complexitylib

- Files: 228 Lean sources under `vendor/complexitylib/Complexitylib/`, the part of the library
  imported by this repository.
- Source: [SamuelSchlesinger/complexitylib](https://github.com/SamuelSchlesinger/complexitylib):
  141 files at commit `d29dc5d8d97de36b7425ded7fd046931a4b6d9fb`, and 87 files at commit
  `1d31cd7627ebca5290ae808c15ed74a49d227baa` of the branch `dev`, which contains the Cook–Levin
  theorem.
- License: Apache License 2.0, reproduced in
  [vendor/complexitylib/LICENSE](vendor/complexitylib/LICENSE) (the same file at both commits).
- Modifications: proof-only edits for Lean 4.37.0 and Mathlib `b19a33d` in four files:
  `Classes/P/Cobham/Internal/Simulate.lean`, `Classes/P/Unary/Internal/Log.lean`,
  `Models/TuringMachine/OutputSemantics/Internal.lean` and `SAT/VerifierTM.lean`. Each begins with
  a three-line notice stating the change. The other 224 files are unchanged.
- Record: [vendor/complexitylib/UPSTREAM_SOURCES.json](vendor/complexitylib/UPSTREAM_SOURCES.json)
  lists each file with its upstream commit and hash, and each edited file with the hash of the
  distributed file and the exact diff from the upstream file. `verify_bundle.py` checks them: an
  unchanged file must match its upstream hash, and reversing the diff of an edited file must give
  back the upstream file.

### Adapted files in `SchubertCounting/FreeField/`

- Files: [QuantumSeries.lean](SchubertCounting/FreeField/QuantumSeries.lean) and
  [QuantumMatrices.lean](SchubertCounting/FreeField/QuantumMatrices.lean).
- Source: OpenAI's Lean proof of the hitting-list theorem for rational formulas,
  [openai/math](https://github.com/openai/math), folder
  `lean/OAI/Computability/RationalHitting/`.
- License: Apache License 2.0, reproduced in
  [SchubertCounting/FreeField/LICENSE](SchubertCounting/FreeField/LICENSE).
- Modifications: ported to Lean v4.37.0 and Mathlib `b19a33d`, moved into the `FreeField`
  namespace, trimmed to the results used here, given docstrings and reformatted, as stated in
  [SchubertCounting/FreeField/NOTICE.md](SchubertCounting/FreeField/NOTICE.md) and in the module
  documentation of each file.

### Adapted file in `SchubertCounting/FlagVarieties/`

- File:
  [GeneralLinearRawLaws.lean](SchubertCounting/FlagVarieties/Foundations/Schemes/GeneralLinearRawLaws.lean).
- Source: `TauCeti/Algebra/AlgebraicGroup/GeneralLinear/Scheme.lean` of
  [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), commit
  `48fe7a5f9ba49e3b1c11a72f54f665abc128b36a`.
- License: Apache License 2.0, the license of this repository.
- Modifications: only the raw-coordinate group laws of the general linear group scheme, which later
  Tau Ceti commits no longer contain, moved into the namespace
  `FlagVarieties.Foundations.GeneralLinearRaw` and ported to Lean v4.37.0, as stated in the
  header of the file, which keeps the Tau Ceti copyright notice.

## Downloaded dependencies

These packages are downloaded by Lake at the revisions pinned in `lakefile.toml` and
`lake-manifest.json`. They are not included in this repository and keep their own
licenses.

- Tau Ceti: [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), commit
  `a02847bdf0813dc023556012e50e2688e974750e` (Apache License 2.0).
- Mathlib: [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4), commit
  `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (Apache License 2.0).
- Their own dependencies, pinned in `lake-manifest.json`: plausible, LeanSearchClient,
  importGraph, proofwidgets, aesop, Qq, batteries (Apache License 2.0) and Cli (MIT License).

## Project license

This repository is licensed under the Apache License 2.0; see [LICENSE](LICENSE) and
[NOTICE](NOTICE).
