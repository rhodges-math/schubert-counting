module

public import SchubertCounting.Paper.CountingPrimeChartScan
public import SchubertCounting.FPLinearAlgebra.ExtCodeStr

/-!
# Loops on tables of numbers

A table of `ℓ` numbers at most `B` is stored as `ℓ` unary codes of width `B`
(`Counting.PrimeChart.utab`). A loop whose round rebuilds the table entry by entry from the
stored entries (`Counting.PrimeChart.tabLoop`) is polynomial-time when every new entry is a
polynomial-time number in every polynomial-time context (`Counting.PrimeChart.tabLoop_mem_FP`),
and it computes the loop on tables while the entries stay at most `B` and each round only reads
the first `ℓ` entries (`Counting.PrimeChart.cv_tabLoop`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra

/-- A table of `ℓ` numbers, each as a unary code of width `B` (values clamped at `B`). -/
def utab (B ℓ : ℕ) (f : ℕ → ℕ) : List Bool :=
  (List.range ℓ).flatMap fun i => ucode B (min (f i) B)

/-- A table of `ℓ` numbers of width `B` has length `ℓ B`. -/
theorem length_utab (B ℓ : ℕ) (f : ℕ → ℕ) : (utab B ℓ f).length = ℓ * B :=
  length_flatMap_range_const ℓ B _ fun _ => length_ucode (min_le_right _ _)

/-- Reading entry `i < ℓ` of a table gives the stored number, clamped at `B`. -/
theorem cv_utab {B ℓ i : ℕ} (f : ℕ → ℕ) (hi : i < ℓ) : cv B (utab B ℓ f) i = min (f i) B := by
  rw [cv, utab, blockOf_flatMap (fun _ => length_ucode (min_le_right _ _)) ℓ i hi, uval_ucode]

/-- **A loop on tables**: `K` rounds, round `k` rebuilding the table from the stored entries. -/
def tabLoop (B ℓ : ℕ) (G : ℕ → (ℕ → ℕ) → ℕ → ℕ) (K : ℕ) (f₀ : ℕ → ℕ) : List Bool :=
  loopN (fun k s => utab B ℓ (G k (cv B s))) K (utab B ℓ f₀)

/-- **Loops on tables compute loops on functions** while the entries stay at most `B` and the
rounds only read the first `ℓ` entries. -/
theorem cv_tabLoop {B ℓ : ℕ} {G : ℕ → (ℕ → ℕ) → ℕ → ℕ} {f₀ : ℕ → ℕ}
    (hloc : ∀ k (f f' : ℕ → ℕ), (∀ i < ℓ, f i = f' i) → ∀ i < ℓ, G k f i = G k f' i)
    (h0 : ∀ i < ℓ, f₀ i ≤ B) : ∀ K, (∀ k < K, ∀ i < ℓ, G k (loopN G k f₀) i ≤ B) →
    ∀ i < ℓ, cv B (tabLoop B ℓ G K f₀) i = loopN G K f₀ i
  | 0, _, i, hi => by rw [tabLoop, loopN_zero, cv_utab _ hi, min_eq_left (h0 i hi), loopN_zero]
  | K + 1, hb, i, hi => by
    have ih := cv_tabLoop hloc h0 K fun k hk => hb k (by omega)
    rw [tabLoop, loopN_succ, cv_utab _ hi, loopN_succ]
    rw [hloc K _ (loopN G K f₀) (by simpa only [tabLoop] using ih) i hi]
    exact min_eq_left (hb K (by omega) i hi)

/-- **Loops on tables are polynomial-time.** -/
theorem tabLoop_mem_FP {B ℓ K : List Bool → ℕ} {G : List Bool → ℕ → (ℕ → ℕ) → ℕ → ℕ}
    {f₀ : List Bool → ℕ → ℕ} (hB : UnaryFn B) (hℓ : UnaryFn ℓ) (hK : UnaryFn K)
    (hf₀ : UnaryFn fun y => f₀ (pairFst y) (pairSnd y).length)
    (hG : ∀ {Z X : List Bool → List Bool} {I T : List Bool → ℕ}, Z ∈ FP → X ∈ FP →
      UnaryFn I → UnaryFn T → UnaryFn fun y => G (Z y) (I y) (cv (B (Z y)) (X y)) (T y)) :
    (fun z => tabLoop (B z) (ℓ z) (G z) (K z) (f₀ z)) ∈ FP := by
  have hctx : (fun q : List Bool => pairFst (pairFst q)) ∈ FP := ctx₂_mem_FP
  have hst : (fun q : List Bool => pairSnd (pairFst q)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hinit : (fun z => utab (B z) (ℓ z) (f₀ z)) ∈ FP :=
    flatMap_range_mem_FP' hℓ (ucode_FP (hB.comp pairFst_mem_FP) (hf₀.min (hB.comp pairFst_mem_FP)))
  refine loopN_mem_FP (step := fun z k s => utab (B z) (ℓ z) (G z k (cv (B z) s))) ?_ hinit hK
    (hℓ.mul hB) (fun _ _ _ _ => length_utab _ _ _) (fun _ => length_utab _ _ _)
  have hZ : (fun y : List Bool => pairFst (pairFst (pairFst y))) ∈ FP := by
    have := mem_FP_comp pairFst_mem_FP hctx; exact this
  have hX : (fun y : List Bool => pairSnd (pairFst (pairFst y))) ∈ FP := by
    have := mem_FP_comp pairFst_mem_FP hst; exact this
  have hBZ : UnaryFn fun y : List Bool => B (pairFst (pairFst (pairFst y))) := hB.comp hZ
  refine flatMap_range_mem_FP' (hℓ.comp hctx) (ucode_FP hBZ ((hG hZ hX
    (UnaryFn.idx.comp pairFst_mem_FP) UnaryFn.idx).min hBZ))

end Counting.PrimeChart
