module

public import SchubertCounting.Paper.CountingPrimeChartPos

/-!
# Numberings by keys, as counts

For an injective key `key : α → ℕ` whose values are the numbers below `K` with a property `N`,
the number of `x` in the numbering by key ranks is the number of `t < key x` with `N`
(`Counting.PrimeChart.keyRank_eq_count`), the number of elements is the number of `t < K` with
`N` (`Counting.PrimeChart.card_eq_count`), and the element of number `ℓ` has the key found by
search (`Counting.PrimeChart.key_symm_eq`). The keys of the incidences are the numbers below
`(m + G)(n + G)` (`Counting.PrimeChart.primeIncKey_lt`, `Counting.PrimeChart.primeIncKey_img`),
so the numbering of the incidences is their key.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming Finset

section Key

variable {α : Type*} [Fintype α] {key : α → ℕ} (hk : Function.Injective key)
  {N : ℕ → Prop} [DecidablePred N] (hN : ∀ t, N t ↔ ∃ x, key x = t)
include hk hN

/-- **The rank of a key** is the number of keys below it. -/
theorem keyRank_eq_count (x : α) : keyRank key x = ((range (key x)).filter N).card := by
  unfold keyRank
  refine card_bij (fun y _ => key y) (fun y hy => mem_filter.2 ⟨mem_range.2
    (mem_filter.1 hy).2, (hN _).2 ⟨y, rfl⟩⟩) (fun a _ b _ h => hk h) (fun t ht => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  obtain ⟨y, rfl⟩ := (hN t).1 h2
  exact ⟨y, mem_filter.2 ⟨mem_univ _, mem_range.1 h1⟩, rfl⟩

/-- **The number of elements** is the number of keys. -/
theorem card_eq_count {K : ℕ} (hK : ∀ x, key x < K) :
    Fintype.card α = ((range K).filter N).card := by
  rw [← card_univ]
  refine card_bij (fun y _ => key y) (fun y _ => mem_filter.2 ⟨mem_range.2 (hK y),
    (hN _).2 ⟨y, rfl⟩⟩) (fun a _ b _ h => ?_) (fun t ht => ?_)
  · exact hk h
  · obtain ⟨y, rfl⟩ := (hN t).1 (mem_filter.1 ht).2
    exact ⟨y, mem_univ _, rfl⟩

/-- **The element of a given number** has the key found by search. -/
theorem key_symm_eq {K : ℕ} (hK : ∀ x, key x < K) (ℓ : Fin (Fintype.card α)) :
    key ((keyRankEquiv hk).symm ℓ) =
      firstIdx (fun t => N t ∧ ((range t).filter N).card = ℓ.val) K := by
  set x := (keyRankEquiv hk).symm ℓ
  have hℓ : ℓ.val = ((range (key x)).filter N).card := by
    rw [← keyRank_eq_count hk hN x, ← keyRankEquiv_apply hk x, Equiv.apply_symm_apply]
  rw [hℓ]
  exact (firstIdx_rank N ((hN _).2 ⟨x, rfl⟩) (hK x)).symm

end Key

variable {n : ℕ} (a' z : Equiv.Perm (Fin n))

/-- Every number below the count of allowed positions is the rank of an allowed position. -/
theorem allowedRank_surj {t : ℕ} (ht : t < Fintype.card (AllowedPos z)) :
    ∃ f : AllowedPos z, allowedRank f = t :=
  ⟨Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl ⟨t, ht⟩, by simp [allowedRank]⟩

/-- The keys of the row blocks are below the number of row blocks. -/
theorem rowBlkKey_lt (e : (chartCols a' z).RowBlk) :
    rowBlkKey a' z e < Fintype.card (AllowedPos z) + (chartSteps a' z).length := by
  rcases e with w | g
  · have := allowedRank_lt (allowedEquiv a' z w); simp only [rowBlkKey]; omega
  · simp only [rowBlkKey]; omega

/-- Every number below the number of row blocks is the key of a row block. -/
theorem rowBlkKey_surj {t : ℕ} (ht : t < Fintype.card (AllowedPos z) + (chartSteps a' z).length) :
    ∃ e, rowBlkKey a' z e = t := by
  by_cases h : t < Fintype.card (AllowedPos z)
  · obtain ⟨f, hf⟩ := allowedRank_surj z h
    exact ⟨.inl ((allowedEquiv a' z).symm f), by simp [rowBlkKey, hf]⟩
  · exact ⟨.inr ⟨t - Fintype.card (AllowedPos z), by omega⟩,
      by simp only [rowBlkKey]; omega⟩

/-- Every number below the number of variable blocks is the key of a variable block. -/
theorem verKey_surj {t : ℕ} (ht : t < n + (chartSteps a' z).length) :
    ∃ v, verKey a' z v = t := by
  by_cases h : t < n
  · exact ⟨.inl ⟨t, h⟩, rfl⟩
  · exact ⟨.inr ⟨t - n, by omega⟩, by simp only [verKey]; omega⟩

/-- The key of an incidence is below the product of the numbers of row and variable blocks. -/
theorem primeIncKey_lt (f : PrimeInc a' z) : primeIncKey a' z f <
    (Fintype.card (AllowedPos z) + (chartSteps a' z).length) * (n + (chartSteps a' z).length) := by
  have h1 := rowBlkKey_lt a' z f.1
  have h2 := verKey_lt a' z f.2
  unfold primeIncKey
  nlinarith

/-- A number is the key of an incidence exactly when it is below the product of the block counts.
-/
theorem primeIncKey_img (t : ℕ) : t <
    (Fintype.card (AllowedPos z) + (chartSteps a' z).length) * (n + (chartSteps a' z).length) ↔
      ∃ f, primeIncKey a' z f = t := by
  refine ⟨fun ht => ?_, fun ⟨f, hf⟩ => hf ▸ primeIncKey_lt a' z f⟩
  have hpos : 0 < n + (chartSteps a' z).length := by
    rcases Nat.eq_zero_or_pos (n + (chartSteps a' z).length) with h | h
    · rw [h, mul_zero] at ht; omega
    · exact h
  obtain ⟨e, he⟩ := rowBlkKey_surj a' z (t := t / (n + (chartSteps a' z).length))
    (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht))
  obtain ⟨v, hv⟩ := verKey_surj a' z (t := t % (n + (chartSteps a' z).length))
    (Nat.mod_lt _ hpos)
  exact ⟨(e, v), by rw [primeIncKey, he, hv]; exact Nat.div_add_mod' t _⟩

end Counting.PrimeChart
