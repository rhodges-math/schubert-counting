module

public import SchubertCounting.SkewFields.MNSeriesInv
public import SchubertCounting.SkewFields.CostOrder
public import SchubertCounting.SkewFields.Closure
public import SchubertCounting.SkewFields.Deletion
public import SchubertCounting.SkewFields.RightRank
public import SchubertCounting.SkewFields.Pencil
public import SchubertCounting.SkewFields.AffineRank
public import SchubertCounting.SkewFields.Systems
public import SchubertCounting.SkewFields.Realization
public import SchubertCounting.SkewFields.OrderChange
public import SchubertCounting.SkewFields.Constants
public import SchubertCounting.SkewFields.CanonicalTestComplete
public import SchubertCounting.SkewFields.CanonicalArith
public import SchubertCounting.SkewFields.FullSupport
public import SchubertCounting.SkewFields.FullFree
public import SchubertCounting.SkewFields.FullLeast
public import SchubertCounting.SkewFields.TightClosure
public import SchubertCounting.SkewFields.WordsCoeff
public import SchubertCounting.SkewFields.Hankel
public import SchubertCounting.SkewFields.HankelInverse
public import SchubertCounting.SkewFields.ProductCanon
public import SchubertCounting.SkewFields.InverseSpec
public import SchubertCounting.SkewFields.InversePieces
public import SchubertCounting.SkewFields.TightValue
public import SchubertCounting.SkewFields.TightLoss
public import SchubertCounting.SkewFields.TightCoeff
public import SchubertCounting.SkewFields.TightPrimary
public import SchubertCounting.SkewFields.TightSystem
public import SchubertCounting.SkewFields.TightFull
public import SchubertCounting.SkewFields.MagnusAutomaton
public import SchubertCounting.SkewFields.MagnusIndep
public import SchubertCounting.SkewFields.MagnusRuns
public import SchubertCounting.SkewFields.MagnusSearch
public import SchubertCounting.SkewFields.MagnusCompare
public import SchubertCounting.SkewFields.MagnusBounds
public import SchubertCounting.SkewFields.SystemsPivot
public import SchubertCounting.SkewFields.SystemsSquare
public import SchubertCounting.SkewFields.SystemsBorder
public import SchubertCounting.SkewFields.SystemsRank
public import SchubertCounting.SkewFields.LayersValue
public import SchubertCounting.SkewFields.DivisionPencil
public import SchubertCounting.SkewFields.LetterRank
public import SchubertCounting.SkewFields.LetterRankSeries
public import SchubertCounting.SkewFields.LetterRankOuter
public import SchubertCounting.SkewFields.MNSeriesScale
public import SchubertCounting.SkewFields.FreeExtension
public import SchubertCounting.SkewFields.FreeExtensionMap
public import SchubertCounting.SkewFields.FreeExtensionBasis
public import SchubertCounting.SkewFields.FreeExtensionSpan
public import SchubertCounting.SkewFields.FreeExtensionCoordinates
public import SchubertCounting.SkewFields.FreeExtensionScale
public import SchubertCounting.SkewFields.FreeExtensionScaleEquiv

/-! # Linear algebra over the free skew field

Malcev–Neumann series `R((G))` over a group with a two-sided invariant total order and their
division ring structure (Higman's lemma); power series in noncommuting variables and the Magnus
expansion of the free group, its injectivity (the run argument), and the order on the free group
at given costs (primary value, then the Magnus order); the division ring `𝔻` as the rational
closure for the Magnus order; the deletion operators `J_ℓ` and the deletion identity; right ranks
of matrices over a division ring and their invariance under extension; the rank formula for affine
pencils, also over a coefficient division ring and with an outer Laurent variable, systems for
rational expressions, the order-change isomorphisms `ψ` and the extension of constants; successive
free extensions of a division ring, their coefficient maps, ground-field coordinates and rescalings
of the letters; canonical representations of word coefficients, their Hankel ranks, products and
inverses; coefficients at a primary value and the tight inverse; Magnus comparison of group
elements; Gaussian elimination over a division ring by pivots with the Schur complement invariant,
its bordered form, and ranks with independent rows and columns; leveled matrices of squares above a
potential.
-/

@[expose] public section
