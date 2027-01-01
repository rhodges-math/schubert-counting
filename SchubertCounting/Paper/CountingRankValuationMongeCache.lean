module

public import SchubertCounting.Paper.CountingRankChart
public import SchubertCounting.Paper.CountingRankValuationList

/-! # Cached integer readings of the standard Monge rows in rank fourteen -/

@[expose] public section

namespace Counting.RankExample.PathValuation

open ValuationDigits

/-- The coordinates in decreasing row order within each strict column, then the diagonal. -/
def mongePositions : List (Fin 14 × Fin 14) :=
  let positions := List.finRange 14
  (positions.flatMap fun j => positions.reverse.filterMap fun i =>
    if j < i then some (i, j) else none) ++ positions.map (fun i => (i, i))

/-- The Monge position list has 105 entries. -/
theorem mongePositions_length : mongePositions.length = 105 := by decide +kernel

/-- The integer `run * 8192 ^ off + 8192 ^ diag`: the base-8192 digits of `run` from place `off`
and a one-digit at place `diag`. -/
def scalarWord (run off diag : ℕ) : ℤ :=
  ((run <<< (13 * off)) + (1 <<< (13 * diag)) : ℕ)

/-- The readings consist of one interval of one-digits followed by a diagonal one-digit. -/
def cachedMongeReadings : Array ℤ :=
  #[
    scalarWord 0x0 92 13,
    scalarWord 0x1 92 13,
    scalarWord 0x0 80 12,
    scalarWord 0x2001 92 13,
    scalarWord 0x1 80 12,
    scalarWord 0x0 69 11,
    scalarWord 0x4002001 92 13,
    scalarWord 0x2001 80 12,
    scalarWord 0x1 69 11,
    scalarWord 0x0 59 10,
    scalarWord 0x8004002001 92 13,
    scalarWord 0x4002001 80 12,
    scalarWord 0x2001 69 11,
    scalarWord 0x1 59 10,
    scalarWord 0x0 50 9,
    scalarWord 0x10008004002001 92 13,
    scalarWord 0x8004002001 80 12,
    scalarWord 0x4002001 69 11,
    scalarWord 0x2001 59 10,
    scalarWord 0x1 50 9,
    scalarWord 0x0 42 8,
    scalarWord 0x20010008004002001 92 13,
    scalarWord 0x10008004002001 80 12,
    scalarWord 0x8004002001 69 11,
    scalarWord 0x4002001 59 10,
    scalarWord 0x2001 50 9,
    scalarWord 0x1 42 8,
    scalarWord 0x0 35 7,
    scalarWord 0x40020010008004002001 92 13,
    scalarWord 0x20010008004002001 80 12,
    scalarWord 0x10008004002001 69 11,
    scalarWord 0x8004002001 59 10,
    scalarWord 0x4002001 50 9,
    scalarWord 0x2001 42 8,
    scalarWord 0x1 35 7,
    scalarWord 0x0 29 6,
    scalarWord 0x80040020010008004002001 92 13,
    scalarWord 0x40020010008004002001 80 12,
    scalarWord 0x20010008004002001 69 11,
    scalarWord 0x10008004002001 59 10,
    scalarWord 0x8004002001 50 9,
    scalarWord 0x4002001 42 8,
    scalarWord 0x2001 35 7,
    scalarWord 0x1 29 6,
    scalarWord 0x0 24 5,
    scalarWord 0x100080040020010008004002001 92 13,
    scalarWord 0x80040020010008004002001 80 12,
    scalarWord 0x40020010008004002001 69 11,
    scalarWord 0x20010008004002001 59 10,
    scalarWord 0x10008004002001 50 9,
    scalarWord 0x8004002001 42 8,
    scalarWord 0x4002001 35 7,
    scalarWord 0x2001 29 6,
    scalarWord 0x1 24 5,
    scalarWord 0x0 20 4,
    scalarWord 0x200100080040020010008004002001 92 13,
    scalarWord 0x100080040020010008004002001 80 12,
    scalarWord 0x80040020010008004002001 69 11,
    scalarWord 0x40020010008004002001 59 10,
    scalarWord 0x20010008004002001 50 9,
    scalarWord 0x10008004002001 42 8,
    scalarWord 0x8004002001 35 7,
    scalarWord 0x4002001 29 6,
    scalarWord 0x2001 24 5,
    scalarWord 0x1 20 4,
    scalarWord 0x0 17 3,
    scalarWord 0x400200100080040020010008004002001 92 13,
    scalarWord 0x200100080040020010008004002001 80 12,
    scalarWord 0x100080040020010008004002001 69 11,
    scalarWord 0x80040020010008004002001 59 10,
    scalarWord 0x40020010008004002001 50 9,
    scalarWord 0x20010008004002001 42 8,
    scalarWord 0x10008004002001 35 7,
    scalarWord 0x8004002001 29 6,
    scalarWord 0x4002001 24 5,
    scalarWord 0x2001 20 4,
    scalarWord 0x1 17 3,
    scalarWord 0x0 15 2,
    scalarWord 0x800400200100080040020010008004002001 92 13,
    scalarWord 0x400200100080040020010008004002001 80 12,
    scalarWord 0x200100080040020010008004002001 69 11,
    scalarWord 0x100080040020010008004002001 59 10,
    scalarWord 0x80040020010008004002001 50 9,
    scalarWord 0x40020010008004002001 42 8,
    scalarWord 0x20010008004002001 35 7,
    scalarWord 0x10008004002001 29 6,
    scalarWord 0x8004002001 24 5,
    scalarWord 0x4002001 20 4,
    scalarWord 0x2001 17 3,
    scalarWord 0x1 15 2,
    scalarWord 0x0 14 1,
    scalarWord 0x1000800400200100080040020010008004002001 92 13,
    scalarWord 0x800400200100080040020010008004002001 80 12,
    scalarWord 0x400200100080040020010008004002001 69 11,
    scalarWord 0x200100080040020010008004002001 59 10,
    scalarWord 0x100080040020010008004002001 50 9,
    scalarWord 0x80040020010008004002001 42 8,
    scalarWord 0x40020010008004002001 35 7,
    scalarWord 0x20010008004002001 29 6,
    scalarWord 0x10008004002001 24 5,
    scalarWord 0x8004002001 20 4,
    scalarWord 0x4002001 17 3,
    scalarWord 0x2001 15 2,
    scalarWord 0x1 14 1,
    scalarWord 0x0 14 0]

/-- The cached Monge readings have 105 entries. -/
theorem cachedMongeReadings_size : cachedMongeReadings.size = 105 := by decide +kernel

/-- The row coefficient used by the streamed and cached Monge readings. -/
def mongeEntry : (Fin 14 × Fin 14) → (Fin 14 × Fin 14) → ℤ
  | (r, c), (u, v) => if c = v ∧ c ≤ u ∧ u ≤ r then 1 else 0

private def checkCache (start count : ℕ) : Bool :=
  (List.range count).all fun i => decide
    (cachedMongeReadings[start + i]?.getD 0 =
      readValuationLookup examplePositions mongePositions mongeEntry (start + i))

private theorem cachedBlock₁ : checkCache 0 35 = true := by decide +kernel
private theorem cachedBlock₂ : checkCache 35 35 = true := by decide +kernel
private theorem cachedBlock₃ : checkCache 70 35 = true := by decide +kernel

private theorem checkedCache_of_span {start count i : ℕ}
    (h : checkCache start count = true) (h₁ : start ≤ i) (h₂ : i < start + count) :
    cachedMongeReadings[i]?.getD 0 =
      readValuationLookup examplePositions mongePositions mongeEntry i := by
  have hi : i - start < count := by omega
  have hm : i - start ∈ List.range count := List.mem_range.2 hi
  have he := List.all_eq_true.1 h _ hm
  have hi' : start + (i - start) = i := by omega
  have he' : cachedMongeReadings[start + (i - start)]?.getD 0 =
      readValuationLookup examplePositions mongePositions mongeEntry (start + (i - start)) :=
    of_decide_eq_true he
  simpa only [hi'] using he'

/-- The cached integral Monge rows agree with the streamed readings at all 105 positions. -/
theorem cachedMongeReadings_eq (i : ℕ) (hi : i < 105) :
    cachedMongeReadings[i]?.getD 0 =
      readValuationLookup examplePositions mongePositions mongeEntry i := by
  by_cases h₁ : i < 35
  · exact checkedCache_of_span cachedBlock₁ (Nat.zero_le i) h₁
  by_cases h₂ : i < 70
  · exact checkedCache_of_span cachedBlock₂ (by omega) h₂
  · exact checkedCache_of_span cachedBlock₃ (by omega) hi

end Counting.RankExample.PathValuation
