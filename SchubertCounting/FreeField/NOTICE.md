# Notice

The files `QuantumSeries.lean` and `QuantumMatrices.lean` of this folder build a division ring of
Hahn series with twisted monomial coefficients and the Weyl lift of matrices into it. They come
from the library `FreeField`, which proves Lemma 3.3 of OpenAI's paper on rational identity
testing (an invertible witness for a nonzero rational formula).

They are adapted from OpenAI's Lean proof (github.com/openai/math,
`lean/OAI/Computability/RationalHitting/`), which is licensed under the Apache License 2.0. A copy
of that license is in `LICENSE` in this folder. The adapted files were ported to Lean v4.35.0-rc3
and Mathlib `b2bf051`, moved into the `FreeField` namespace, trimmed to the results used here,
given docstrings and reformatted; each states its source in its module documentation.
`Main.lean` is new.
