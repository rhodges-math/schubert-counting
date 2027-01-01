module

public import SchubertCounting.Paper.CountingGaussTransferSplitSeries

/-!
# Projecting the split leading valuation

Taking the primary part of a leading series value commutes with the least
entry comparison after a faithful coefficient splitting.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries
open scoped BigOperators

section Faithful

variable {G D E ι : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable [Ring D] [Ring E] [Fintype ι] [DecidableEq ι]

/-- An injective splitting representation stays injective on series. -/
theorem splitSeriesHom_injective (φ : D →+* Matrix ι ι E) (hφ : Function.Injective φ) :
    Function.Injective (splitSeriesHom (G := G) φ) := by
  intro f g h
  apply MNSeries.ext
  funext a
  apply hφ
  apply Matrix.ext
  intro i j
  simpa only [coeff_splitSeriesHom] using
    congrArg (fun M : Matrix ι ι (MNSeries G E) => (M i j).coeff a) h

end Faithful

variable {Γ Δ D E ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
variable [DivisionRing D] [DivisionRing E] [Fintype ι] [DecidableEq ι]

/-- An ordered projection of the cyclic series valuation is the least of the
same projected valuations on the split entries. -/
theorem leadingVal_map_eq_split_inf (φ : D →+* Matrix ι ι E) (hφ : Function.Injective φ)
    (π : WithTop Γ →+o WithTop Δ) (hπ : π ⊤ = ⊤)
    (f : MNSeries (Multiplicative Γ) D) :
    (leadingVal.map π hπ) f = Finset.univ.inf
      (fun k : ι × ι => (leadingVal.map π hπ) (splitSeriesHom φ f k.1 k.2)) := by
  simp only [AddValuation.map_apply]
  by_cases hf : f = 0
  · simp [hf, hπ]
  apply le_antisymm
  · exact Finset.le_inf_iff.mpr fun k _ => π.monotone' (leadingVal_le_splitSeriesHom φ f k.1 k.2)
  · obtain ⟨i, j, hij⟩ := exists_splitSeriesHom_leadingVal_eq φ hφ hf
    rw [← hij]
    exact Finset.inf_le (Finset.mem_univ (i, j))

end Counting.GaussSeries
