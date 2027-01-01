module

public import SchubertCounting.Paper.CountingTriangleLatticeCost
public import SchubertCounting.Paper.CountingTriangleLatticeColumn

/-! # Extending the exchange square from the affected pivots to full vectors -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]

/-- A local equality on the affected pair implies the same equality for full pivot vectors. -/
theorem pivotStepCost_square_of_pair {l r : ι} (hlr : l ≠ r)
    (a b a' b' : ι → V) (hfix : ∀ i, i ≠ l → i ≠ r → b i = a i ∧ b' i = a' i)
    (hpair : pivotEdgeCost (a l, a r) (b l, b r) + pivotEdgeCost (b l, b r) (b' l, b' r) =
      pivotEdgeCost (a l, a r) (a' l, a' r) + pivotEdgeCost (a' l, a' r) (b' l, b' r)) :
    pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' := by
  classical
  let edge (u v : ι → V) (i : ι) := (1 / 2 : ℚ) • ((u i + v i) ⊗ₜ[ℚ] (v i - u i))
  let d (i : ι) := edge a b i + edge b b' i - (edge a a' i + edge a' b' i)
  have hd : ∑ i, d i = 0 := calc
    _ = ∑ i ∈ ({l, r} : Finset ι), d i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hi' : i ≠ l ∧ i ≠ r := by simpa using hi
      obtain ⟨ha, ha'⟩ := hfix i hi'.1 hi'.2
      simp [d, edge, ha, ha']
    _ = 0 := by
      rw [Finset.sum_insert (by simpa using hlr), Finset.sum_singleton]
      apply Eq.trans ?_ (sub_eq_zero.mpr hpair)
      simp only [d, edge, pivotEdgeCost, smul_add]
      abel
  apply sub_eq_zero.mp
  simpa only [d, edge, pivotStepCost, pivotPairing, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.smul_sum, Pi.add_apply, Pi.sub_apply] using hd

/-- An adjacent swap preserves the order of two positions unless it exchanges that pair. -/
theorem adjSwap_order_preserved {m : ℕ} (i : Fin m) {j k : Fin (m + 1)}
    (h : ¬(j = letterLeft (n := m + 1) i ∧ k = letterRight (n := m + 1) i))
    (h' : ¬(j = letterRight (n := m + 1) i ∧ k = letterLeft (n := m + 1) i)) :
    adjSwap (n := m + 1) i j < adjSwap (n := m + 1) i k ↔ j < k := by
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let s := adjSwap (n := m + 1) i
  have hs (j : Fin (m + 1)) : (s j).val =
      if j = l then r.val else if j = r then l.val else j.val := by
    split_ifs with hj hj'
    · rw [hj]
      exact congrArg Fin.val (Equiv.swap_apply_left l r)
    · rw [hj']
      exact congrArg Fin.val (Equiv.swap_apply_right l r)
    · rw [adjSwap_apply_of_ne (n := m + 1) i hj hj']
  change (s j).val < (s k).val ↔ j.val < k.val
  rw [hs, hs]
  split_ifs <;> simp only [Fin.ext_iff, l, r, letterLeft, letterRight, Fin.val_mk] at * <;> omega

end Counting
