import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Regular bipartite multigraphs split into perfect matchings

The combinatorial step in the proof of the block matching rule. A bipartite multigraph on two
copies of a finite set `ι` is given by its count matrix `c : ι → ι → ℕ`. If every row and every
column sum is `h`, the multigraph is the union of `h` perfect matchings.

* `exists_perm_of_regular`: for `h > 0` some permutation uses only edges present. Any set of
  rows has at least as many neighbours, by counting edges; Hall's theorem then gives a perfect
  matching.
* `exists_perms_of_regular`: remove a perfect matching and repeat.
-/

namespace Counting

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Marriage condition by counting edges.** A count matrix with all row and column sums equal
to `h > 0` admits a permutation `τ` with `c i (τ i) ≠ 0` for all `i`. -/
theorem exists_perm_of_regular {h : ℕ} (hh : 0 < h) (c : ι → ι → ℕ)
    (hr : ∀ i, ∑ j, c i j = h) (hc : ∀ j, ∑ i, c i j = h) :
    ∃ τ : Equiv.Perm ι, ∀ i, c i (τ i) ≠ 0 := by
  let t : ι → Finset ι := fun i => univ.filter fun j => c i j ≠ 0
  have hall : ∀ A : Finset ι, #A ≤ #(A.biUnion t) := by
    intro A
    have h1 : ∑ i ∈ A, ∑ j ∈ A.biUnion t, c i j = #A * h := by
      rw [card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [one_mul, ← hr i]
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      by_contra hne
      exact hj (mem_biUnion.2 ⟨i, hi, by simp [t, hne]⟩)
    have h2 : ∑ i ∈ A, ∑ j ∈ A.biUnion t, c i j ≤ #(A.biUnion t) * h := by
      rw [sum_comm, card_eq_sum_ones, sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [one_mul, ← hc j]
      exact sum_le_sum_of_subset (subset_univ _)
    rw [h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 hh
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => ?_⟩
  simpa [t] using hft i

/-- **König's splitting.** A count matrix with all row and column sums equal to `h` is the sum
of the permutation matrices of `h` permutations: `c i j` is the number of `k` with
`ρ k i = j`. -/
theorem exists_perms_of_regular : ∀ (h : ℕ) (c : ι → ι → ℕ),
    (∀ i, ∑ j, c i j = h) → (∀ j, ∑ i, c i j = h) →
    ∃ ρ : Fin h → Equiv.Perm ι, ∀ i j, c i j = #(univ.filter fun k => ρ k i = j)
  | 0, c, hr, _ => by
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have : c i j = 0 := (sum_eq_zero_iff.1 (hr i)) j (mem_univ _)
    simp [this]
  | h + 1, c, hr, hc => by
    obtain ⟨τ, hτ⟩ := exists_perm_of_regular (Nat.succ_pos h) c hr hc
    let c' : ι → ι → ℕ := fun i j => c i j - if τ i = j then 1 else 0
    have hsplit : ∀ i j, c i j = c' i j + if τ i = j then 1 else 0 := by
      intro i j
      simp only [c']
      split_ifs with he
      · have := hτ i; rw [he] at this; omega
      · simp
    have hr' : ∀ i, ∑ j, c' i j = h := by
      intro i
      have e := hr i
      simp_rw [hsplit i, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at e
      omega
    have hc' : ∀ j, ∑ i, c' i j = h := by
      intro j
      have e := hc j
      simp_rw [hsplit _ j, sum_add_distrib, ← Equiv.eq_symm_apply, sum_ite_eq',
        mem_univ, ite_true] at e
      omega
    obtain ⟨ρ, hρ⟩ := exists_perms_of_regular h c' hr' hc'
    refine ⟨Fin.cons τ ρ, fun i j => ?_⟩
    rw [hsplit i j, hρ i j, card_filter, card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

end Counting
