module

public import SchubertCounting.Paper.CountingPerturbKonig
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Tactic.DSimpPercent

/-!
# Least matchings and the block pattern of a permutation

A *matching* of a square scalar matrix `M` indexed by `ι` is a permutation `σ`, column `i` going
to row `σ i`; its *cost* is the sum of the values of the entries `M (σ i) i` (`⊤` when an entry
is zero, so only matchings by nonzero entries have finite cost). `σ₀` is the *unique least cost
matching* when its cost is finite and every other matching costs strictly more.

A permutation `π` of `Fin h × ι` (a term of the determinant of a matrix in `h × h` blocks, the
block index second) has a *block pattern*: the multigraph with an edge from column block `x.2`
to row block `(π x).2` for each `x`. It is `h`-regular, so it splits into `h` matchings
(`exists_perms_blockPair`, König). This gives the two estimates of the proof of the block
matching rule:
* `nsmul_lt_blockCost`: every term has value at least `h δ`, and equality needs all `h`
  matchings to be `σ₀`;
* `blockCost_erase`: for a cofactor term (one extra edge adjoined) the value splits as `h - 1`
  full matchings and one matching of the scalar cofactor.
-/

@[expose] public section

namespace Counting

open Finset LinearOrderedAddCommGroupWithTop

section counts

variable {α β : Type*} [Fintype β] [DecidableEq β] {N : Type*} [AddCommMonoid N]

/-- A sum through a map, collected by fibres. -/
theorem sum_comp_eq_sum_card_nsmul (s : Finset α) (g : α → β) (f : β → N) :
    ∑ a ∈ s, f (g a) = ∑ b, #{a ∈ s | g a = b} • f b := by
  rw [← Finset.sum_fiberwise s g (fun a => f (g a))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const]

/-- Two maps with the same fibre counts have the same sums. -/
theorem sum_comp_eq_of_card {γ : Type*} (s : Finset α) (t : Finset γ) (g : α → β)
    (g' : γ → β) (hc : ∀ b, #{a ∈ s | g a = b} = #{c ∈ t | g' c = b}) (f : β → N) :
    ∑ a ∈ s, f (g a) = ∑ c ∈ t, f (g' c) := by
  rw [sum_comp_eq_sum_card_nsmul, sum_comp_eq_sum_card_nsmul]
  simp_rw [hc]

end counts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block pattern of a permutation of `Fin h × ι`: the edge from column block `x.2` to row
block `(π x).2`, written as the pair (row block, column block). -/
def blockPair {h : ℕ} (π : Equiv.Perm (Fin h × ι)) (x : Fin h × ι) : ι × ι := ((π x).2, x.2)

/-- Each block of `Fin h × ι` has `h` elements. -/
theorem card_snd_eq (h : ℕ) (i : ι) : #{x : Fin h × ι | x.2 = i} = h := by
  rw [card_filter, Fintype.sum_prod_type]
  simp

/-- **The block pattern splits into `h` matchings.** -/
theorem exists_perms_blockPair (h : ℕ) (π : Equiv.Perm (Fin h × ι)) :
    ∃ ρ : Fin h → Equiv.Perm ι, ∀ p : ι × ι,
      #{x | blockPair π x = p} = #{y : Fin h × ι | (ρ y.1 y.2, y.2) = p} := by
  let c : ι → ι → ℕ := fun i j => #{x ∈ ({x : Fin h × ι | x.2 = i} : Finset _) | (π x).2 = j}
  have hr : ∀ i, ∑ j, c i j = h := by
    intro i
    rw [← card_snd_eq h i]
    exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ ((π x).2))).symm
  have hc : ∀ j, ∑ i, c i j = h := by
    intro j
    have e : ∀ i, c i j = #{x ∈ ({x | (π x).2 = j} : Finset (Fin h × ι)) | x.2 = i} := by
      intro i; simp only [c, filter_filter]; congr 1; ext x; simp [and_comm]
    simp_rw [e]
    rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ x.2)]
    exact (card_equiv π (by simp)).trans (card_snd_eq h j)
  obtain ⟨ρ, hρ⟩ := exists_perms_of_regular h c hr hc
  refine ⟨ρ, fun p => ?_⟩
  have e1 : #{x | blockPair π x = p} = c p.2 p.1 := by
    simp only [c, filter_filter, blockPair]; congr 1; ext x
    simp [Prod.ext_iff, and_comm]
  have e2 : #{y : Fin h × ι | (ρ y.1 y.2, y.2) = p} = #{k | ρ k p.2 = p.1} := by
    rw [card_filter, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [Prod.ext_iff]
    rw [sum_eq_single p.2 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e1, e2, hρ]

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable (v : AddValuation K Γ₀)

/-- The cost of the matching `σ` of `M` (column `i` to row `σ i`). -/
def matchCost (M : Matrix ι ι K) (σ : Equiv.Perm ι) : Γ₀ := ∑ i, v (M (σ i) i)

/-- `σ₀` is the unique least cost matching of `M`. -/
def IsUniqueLeast (M : Matrix ι ι K) (σ₀ : Equiv.Perm ι) : Prop :=
  matchCost v M σ₀ ≠ ⊤ ∧ ∀ σ, σ ≠ σ₀ → matchCost v M σ₀ < matchCost v M σ

variable {v}

/-- The unique least matching costs at most every matching. -/
theorem IsUniqueLeast.le {M : Matrix ι ι K} {σ₀ : Equiv.Perm ι} (hM : IsUniqueLeast v M σ₀)
    (σ : Equiv.Perm ι) : matchCost v M σ₀ ≤ matchCost v M σ := by
  by_cases h : σ = σ₀
  · rw [h]
  · exact (hM.2 σ h).le

/-- A multiple of a finite value is finite. -/
theorem nsmul_ne_top' {a : Γ₀} (ha : a ≠ ⊤) (n : ℕ) : n • a ≠ ⊤ := by
  induction n with
  | zero => rw [zero_nsmul]; exact zero_ne_top
  | succ n ih =>
    rw [succ_nsmul]
    exact isAddUnit_iff.1 ((isAddUnit_iff.2 ih).add (isAddUnit_iff.2 ha))

/-- The value of a block term is the total cost of the `h` matchings of its pattern. -/
theorem sum_blockPair_eq (h : ℕ) (π : Equiv.Perm (Fin h × ι)) (ρ : Fin h → Equiv.Perm ι)
    (hρ : ∀ p : ι × ι, #{x | blockPair π x = p} = #{y : Fin h × ι | (ρ y.1 y.2, y.2) = p})
    (F : ι × ι → Γ₀) : ∑ x, F (blockPair π x) = ∑ k, ∑ i, F (ρ k i, i) := by
  rw [sum_comp_eq_of_card univ univ (blockPair π) (fun y : Fin h × ι => (ρ y.1 y.2, y.2)) hρ,
    Fintype.sum_prod_type]

/-- **Equality needs all `h` matchings to be `σ₀`**: a block term leaving the blocks of `σ₀`
has value strictly above `h δ`. -/
theorem nsmul_lt_blockCost {M : Matrix ι ι K} {σ₀ : Equiv.Perm ι} (hM : IsUniqueLeast v M σ₀)
    {h : ℕ} (π : Equiv.Perm (Fin h × ι)) (hπ : ∃ x, (π x).2 ≠ σ₀ x.2) :
    h • matchCost v M σ₀ < ∑ x, v (M (π x).2 x.2) := by
  obtain ⟨ρ, hρ⟩ := exists_perms_blockPair h π
  have e := sum_blockPair_eq h π ρ hρ fun p => v (M p.1 p.2)
  simp only [blockPair] at e
  rw [e]
  obtain ⟨x, hx⟩ := hπ
  have hk : ∃ k, ρ k ≠ σ₀ := by
    by_contra hall
    push Not at hall
    have h1 := hρ (blockPair π x)
    have h0 : #{y : Fin h × ι | (ρ y.1 y.2, y.2) = blockPair π x} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ hy
      simp only [blockPair, Prod.ext_iff, hall] at hy
      exact hx (hy.2 ▸ hy.1.symm)
    rw [h0, card_eq_zero, filter_eq_empty_iff] at h1
    exact h1 (mem_univ x) rfl
  obtain ⟨k, hk⟩ := hk
  have hne : ∑ k' ∈ univ.erase k, matchCost v M σ₀ ≠ ⊤ := by
    rw [sum_const]; exact nsmul_ne_top' hM.1 _
  have e1 : h • matchCost v M σ₀ = matchCost v M σ₀ + ∑ k' ∈ univ.erase k, matchCost v M σ₀ := by
    have := add_sum_erase univ (fun _ : Fin h => matchCost v M σ₀) (mem_univ k)
    rw [this, sum_const, card_univ, Fintype.card_fin]
  calc h • matchCost v M σ₀ = matchCost v M σ₀ + ∑ k' ∈ univ.erase k, matchCost v M σ₀ := e1
    _ < matchCost v M (ρ k) + ∑ k' ∈ univ.erase k, matchCost v M σ₀ :=
        (add_lt_add_iff_left_of_ne_top hne).2 (hM.2 _ hk)
    _ ≤ matchCost v M (ρ k) + ∑ k' ∈ univ.erase k, matchCost v M (ρ k') :=
        add_le_add_right (sum_le_sum fun k' _ => hM.le _) _
    _ = ∑ k', ∑ i, v (M (ρ k' i) i) := add_sum_erase _ (fun k' => matchCost v M (ρ k')) (mem_univ k)

variable (v) in
/-- The cost of a matching `ρ` of the scalar cofactor deleting column `i` and row `ρ i`. -/
def minorCost (M : Matrix ι ι K) (ρ : Equiv.Perm ι) (i : ι) : Γ₀ :=
  ∑ i' ∈ univ.erase i, v (M (ρ i') i')

/-- **Cofactor terms.** For a term with an extra edge from `x₀` to `π x₀`, the value of the
remaining entries is the cost of `h - 1` full matchings plus that of a matching of the scalar
cofactor deleting column `x₀.2` and row `(π x₀).2`. -/
theorem blockCost_erase {M : Matrix ι ι K} {σ₀ : Equiv.Perm ι} (hM : IsUniqueLeast v M σ₀)
    {h : ℕ} (π : Equiv.Perm (Fin h × ι)) (x₀ : Fin h × ι) :
    ∃ ρ : Equiv.Perm ι, ρ x₀.2 = (π x₀).2 ∧
      (h - 1) • matchCost v M σ₀ + minorCost v M ρ x₀.2 ≤
        ∑ x ∈ univ.erase x₀, v (M (π x).2 x.2) := by
  obtain ⟨ρ, hρ⟩ := exists_perms_blockPair h π
  have hk : ∃ k, ρ k x₀.2 = (π x₀).2 := by
    have h1 := hρ (blockPair π x₀)
    have hpos : 0 < #{x | blockPair π x = blockPair π x₀} :=
      card_pos.2 ⟨x₀, by simp⟩
    rw [h1] at hpos
    obtain ⟨y, hy⟩ := card_pos.1 hpos
    simp only [mem_filter, mem_univ, true_and, blockPair, Prod.ext_iff] at hy
    exact ⟨y.1, by rw [← hy.2]; exact hy.1⟩
  obtain ⟨k₀, hk₀⟩ := hk
  refine ⟨ρ k₀, hk₀, ?_⟩
  have hc : ∀ p, #{x ∈ univ.erase x₀ | blockPair π x = p} =
      #{y ∈ univ.erase (k₀, x₀.2) | (ρ y.1 y.2, y.2) = p} := by
    intro p
    rw [filter_erase, filter_erase]
    by_cases hp : blockPair π x₀ = p
    · rw [card_erase_of_mem (by simp [hp]), card_erase_of_mem, hρ p]
      simp only [mem_filter, mem_univ, true_and]
      rw [← hp, blockPair, hk₀]
    · rw [erase_eq_of_notMem (by simp [hp]), erase_eq_of_notMem, hρ p]
      simp only [mem_filter, mem_univ, true_and]
      rw [hk₀]; exact fun e => hp (by rw [← e]; rfl)
  have e := sum_comp_eq_of_card _ _ _ _ hc fun p => v (M p.1 p.2)
  simp only [blockPair] at e
  rw [e]
  -- split the sum over `y ≠ (k₀, x₀.2)` into the rows `k ≠ k₀` and the cofactor row `k₀`
  have split : ∑ y ∈ univ.erase (k₀, x₀.2), v (M (ρ y.1 y.2) y.2) =
      minorCost v M (ρ k₀) x₀.2 + ∑ k ∈ univ.erase k₀, matchCost v M (ρ k) := by
    rw [← filter_ne' univ, sum_filter, Fintype.sum_prod_type,
      ← add_sum_erase _ _ (mem_univ k₀)]
    congr 1
    · rw [minorCost, ← filter_ne' univ, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp [Prod.ext_iff]
    · refine sum_congr rfl fun k hk => ?_
      rw [matchCost]
      refine sum_congr rfl fun i _ => ?_
      have hne : (k, i) ≠ (k₀, x₀.2) := fun e' => (ne_of_mem_erase hk) (Prod.ext_iff.1 e').1
      simp [hne]
  have e2 : ∑ _k ∈ univ.erase k₀, matchCost v M σ₀ = (h - 1) • matchCost v M σ₀ := by
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [split, add_comm, ← e2]
  exact add_le_add_right (sum_le_sum fun k _ => hM.le _) _

end Counting
