module

public import SchubertCounting.Paper.CountingFPNormRankStepCode

/-!
# Uniform width for the rank queries
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open Complexity LinearProgramming SkewFP

/-- An elimination width covering all rank queries in the rank loop. -/
def algoRankWidth (g e m n : ℕ) : ℕ :=
  widthD g (e * (m * algoQueryCap n) + n * algoQueryCap n)

/-- Every rank query inside the stated capacity fits the uniform width. -/
theorem widthD_le_algoRankWidth {g e m n h : ℕ} (hh : h ≤ algoQueryCap n) :
    widthD g (e * (m * h) + n * h) ≤ algoRankWidth g e m n := by
  unfold algoRankWidth widthD width₀
  gcongr

/-- The largest substitution passed to rank queries is unary polynomial-time. -/
theorem algoQueryCap_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun q => algoQueryCap (N q) :=
  let hN₁ := hN.add (UnaryFn.const 1)
  let hC := (hN.mul hN₁).add (UnaryFn.const 2)
  (algoCapacity_unary hN).max (((hC.mul hC).add (UnaryFn.const 1)).mul hN₁)

/-- The uniform width is unary polynomial-time. -/
theorem algoRankWidth_unary {G E M N : List Bool → ℕ}
    (hG : UnaryFn G) (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) :
    UnaryFn fun q => algoRankWidth (G q) (E q) (M q) (N q) := by
  have j := algoQueryCap_unary hN
  have hL := (UnaryFn.const 1).add ((UnaryFn.const 2).mul hG)
  have hRows := (hE.mul (hM.mul j)).add (hN.mul j)
  have h₀ := hL.mul (hRows.add (UnaryFn.const 2))
  exact hL.mul ((hL.mul ((UnaryFn.const 2).mul h₀)).add h₀)

end FPNormRank

end Counting

