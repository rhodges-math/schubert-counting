module

public import SchubertCounting.Encodings.AdjacentSorting
public import SchubertCounting.Encodings.AdjacentSortingLoop
public import SchubertCounting.Encodings.BoundedLists
public import SchubertCounting.Encodings.BoundedPermutations
public import SchubertCounting.Encodings.BoundedSortingQuery
public import SchubertCounting.Encodings.Encoding
public import SchubertCounting.Encodings.FiniteCodeOrder
public import SchubertCounting.Encodings.Instances
public import SchubertCounting.Encodings.IntEncode
public import SchubertCounting.Encodings.InversionCount
public import SchubertCounting.Encodings.Lists
public import SchubertCounting.Encodings.NaturalBinaryOutput
public import SchubertCounting.Encodings.NaturalBits
public import SchubertCounting.Encodings.NaturalRecord
public import SchubertCounting.Encodings.Parse
public import SchubertCounting.Encodings.PermutationCode
public import SchubertCounting.Encodings.PermutationCodeCorrectness
public import SchubertCounting.Encodings.PermutationCodeFP
public import SchubertCounting.Encodings.PermutationCodeValidation
public import SchubertCounting.Encodings.PermutationCodeWrite
public import SchubertCounting.Encodings.Polyhedron
public import SchubertCounting.Encodings.PositiveIntegers
public import SchubertCounting.Encodings.TokenReconstruction
public import SchubertCounting.Encodings.TokenStreams
public import SchubertCounting.Encodings.UnaryEncoding

/-!
# Encodings

Binary encodings of natural numbers, lists and permutation triples, including the input code
(`PermutationCode`) of *A Schubert Sandwich: #P-Hardness and Conditional Completeness*
(arXiv:2612.11453), with their polynomial-time parsing.
-/

@[expose] public section
