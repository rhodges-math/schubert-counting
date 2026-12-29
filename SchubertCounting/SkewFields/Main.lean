import SchubertCounting.SkewFields.MNSeriesInv
import SchubertCounting.SkewFields.CostOrder
import SchubertCounting.SkewFields.Closure
import SchubertCounting.SkewFields.Deletion
import SchubertCounting.SkewFields.RightRank
import SchubertCounting.SkewFields.Pencil
import SchubertCounting.SkewFields.AffineRank
import SchubertCounting.SkewFields.Systems
import SchubertCounting.SkewFields.Realization
import SchubertCounting.SkewFields.OrderChange
import SchubertCounting.SkewFields.Constants
import SchubertCounting.SkewFields.CanonicalTestComplete
import SchubertCounting.SkewFields.CanonicalArith
import SchubertCounting.SkewFields.FullSupport
import SchubertCounting.SkewFields.FullFree
import SchubertCounting.SkewFields.FullLeast
import SchubertCounting.SkewFields.TightClosure
import SchubertCounting.SkewFields.WordsCoeff
import SchubertCounting.SkewFields.Hankel
import SchubertCounting.SkewFields.HankelInverse
import SchubertCounting.SkewFields.ProductCanon
import SchubertCounting.SkewFields.InverseSpec
import SchubertCounting.SkewFields.InversePieces
import SchubertCounting.SkewFields.TightValue
import SchubertCounting.SkewFields.TightLoss
import SchubertCounting.SkewFields.TightCoeff
import SchubertCounting.SkewFields.TightPrimary
import SchubertCounting.SkewFields.TightSystem
import SchubertCounting.SkewFields.TightFull
import SchubertCounting.SkewFields.MagnusAutomaton
import SchubertCounting.SkewFields.MagnusIndep
import SchubertCounting.SkewFields.MagnusRuns
import SchubertCounting.SkewFields.MagnusSearch
import SchubertCounting.SkewFields.MagnusCompare
import SchubertCounting.SkewFields.MagnusBounds
import SchubertCounting.SkewFields.SystemsPivot
import SchubertCounting.SkewFields.SystemsSquare
import SchubertCounting.SkewFields.SystemsBorder
import SchubertCounting.SkewFields.SystemsRank
import SchubertCounting.SkewFields.LayersValue
import SchubertCounting.SkewFields.DivisionPencil
import SchubertCounting.SkewFields.LetterRank
import SchubertCounting.SkewFields.LetterRankSeries
import SchubertCounting.SkewFields.LetterRankOuter
import SchubertCounting.SkewFields.MNSeriesScale
import SchubertCounting.SkewFields.FreeExtension
import SchubertCounting.SkewFields.FreeExtensionMap
import SchubertCounting.SkewFields.FreeExtensionBasis
import SchubertCounting.SkewFields.FreeExtensionSpan
import SchubertCounting.SkewFields.FreeExtensionCoordinates
import SchubertCounting.SkewFields.FreeExtensionScale
import SchubertCounting.SkewFields.FreeExtensionScaleEquiv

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
