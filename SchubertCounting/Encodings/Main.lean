import SchubertCounting.Encodings.AdjacentSorting
import SchubertCounting.Encodings.AdjacentSortingLoop
import SchubertCounting.Encodings.BoundedLists
import SchubertCounting.Encodings.BoundedPermutations
import SchubertCounting.Encodings.BoundedSortingQuery
import SchubertCounting.Encodings.Encoding
import SchubertCounting.Encodings.FiniteCodeOrder
import SchubertCounting.Encodings.Instances
import SchubertCounting.Encodings.IntEncode
import SchubertCounting.Encodings.InversionCount
import SchubertCounting.Encodings.Lists
import SchubertCounting.Encodings.NaturalBinaryOutput
import SchubertCounting.Encodings.NaturalBits
import SchubertCounting.Encodings.NaturalRecord
import SchubertCounting.Encodings.Parse
import SchubertCounting.Encodings.PermutationCode
import SchubertCounting.Encodings.PermutationCodeCorrectness
import SchubertCounting.Encodings.PermutationCodeFP
import SchubertCounting.Encodings.PermutationCodeValidation
import SchubertCounting.Encodings.PermutationCodeWrite
import SchubertCounting.Encodings.Polyhedron
import SchubertCounting.Encodings.PositiveIntegers
import SchubertCounting.Encodings.TokenReconstruction
import SchubertCounting.Encodings.TokenStreams
import SchubertCounting.Encodings.UnaryEncoding

/-!
# Encodings

Binary encodings of natural numbers, lists and permutation triples, including the input code
(`PermutationCode`) of *A Schubert Sandwich: #P-Hardness and Conditional Completeness*
(arXiv:2612.11453), with their polynomial-time parsing.
-/
