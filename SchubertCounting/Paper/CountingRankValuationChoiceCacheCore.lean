import SchubertCounting.Paper.CountingRankForest

/-! # Compact encoding of the terms in a rank-fourteen retained pair -/

namespace Counting.RankExample

deriving instance DecidableEq for ExampleTerm
deriving instance DecidableEq for ExampleChoice

namespace PathValuation

private def exampleTermOfPackedWord (word : ℕ) : ExampleTerm :=
  let letter := (word / 512) % 64
  ⟨word % 512, if letter = 0 then none else some (letter - 1), decide (32768 ≤ word)⟩

/-- Decode the two retained terms and an optional omitted term. The reserved third
word records a binomial. -/
def exampleChoiceOfPackedWord (word : ℕ) : ExampleChoice :=
  let omitted := word / 4294967296
  ⟨exampleTermOfPackedWord (word % 65536), exampleTermOfPackedWord ((word / 65536) % 65536),
    if omitted = 65535 then none else some (exampleTermOfPackedWord omitted)⟩

end PathValuation
end Counting.RankExample
