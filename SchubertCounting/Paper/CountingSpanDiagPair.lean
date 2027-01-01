module

public import SchubertCounting.Paper.CountingSpanSwapPivotSum
public import SchubertCounting.Paper.CountingSpanUpperAction

/-! # Diagonal pairings under adjacent exchanges -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

private theorem sum_two_positions {ι T : Type*} [DecidableEq ι] [Fintype ι] [AddCommMonoid T]
    {a b : ι} (hab : a ≠ b) (f : ι → T) (h : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k, f k = f a + f b := by
  have hb : b ∈ (Finset.univ : Finset ι).erase a := Finset.mem_erase.mpr
    ⟨hab.symm, Finset.mem_univ b⟩
  have hzero : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_erase.mp hk
    exact h k (Finset.mem_erase.mp hk'.2).1 hk'.1
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f hb, hzero, add_zero]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem swap_pair_tensor (a b a' b' l r : V) (h : a' + b' = a + b) :
    (r ⊗ₜ[ℚ] a' - l ⊗ₜ[ℚ] a) + (l ⊗ₜ[ℚ] b' - r ⊗ₜ[ℚ] b) =
      (l - r) ⊗ₜ[ℚ] (b' - a) := by
  rw [eq_sub_iff_add_eq.mpr h]
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  abel

variable {n : ℕ} {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- An adjacent conjugation permutes the diagonal entries. -/
theorem diag_adjSwap_conj (B : Matrix (Fin n) (Fin n) K) (i : Fin (n - 1)) (k : Fin n) :
    (permBlock (adjSwap i) * B * permBlock (adjSwap i) : Matrix (Fin n) (Fin n) K) k k =
      B (adjSwap i k) (adjSwap i k) := by
  have hsymm : (adjSwap i).symm = adjSwap i := Equiv.symm_swap _ _
  rw [permBlock_mul_mul_permBlock_apply, hsymm]

/-- The change of a diagonal-pivot pairing is supported on the exchanged pair. -/
theorem rowUpperDelta_conj_adjSwap (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (B : Matrix (Fin n) (Fin n) K)
    (i : Fin (n - 1)) :
    rowUpperDelta ν ψ (permBlock (adjSwap i) * B * permBlock (adjSwap i))
        (permBlock (adjSwap i) * A) =
      rowUpperDelta ν ψ B A + (ψ (val0 ν (B (letterLeft i) (letterLeft i))) -
          ψ (val0 ν (B (letterRight i) (letterRight i)))) ⊗ₜ[ℚ]
        (ψ (bottomPivotValue ν (permBlock (adjSwap i) * A) (letterRight i)) -
          ψ (bottomPivotValue ν A (letterLeft i))) := by
  let L := letterLeft i
  let R := letterRight i
  let Q : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
  let l (j : Fin n) := ψ (val0 ν (B j j))
  let d (j : Fin n) := ψ (bottomPivotValue ν A j)
  let d' (j : Fin n) := ψ (bottomPivotValue ν (Q * A) j)
  let f (j : Fin n) : V ⊗[ℚ] V := l (adjSwap i j) ⊗ₜ[ℚ] d' j - l j ⊗ₜ[ℚ] d j
  have hpair : d' L + d' R = d L + d R := by
    simp only [d, d', L, R, Q, ← map_add, bottomPivotValue_adj_sum ν hA]
  have hzero (j : Fin n) (hL : j ≠ L) (hR : j ≠ R) : f j = 0 := by
    have hs : adjSwap i j = j := Equiv.swap_apply_of_ne_of_ne hL hR
    have hd : d' j = d j := congrArg ψ (bottomPivotValue_adj_of_ne ν A i hL hR)
    simp [f, hs, hd]
  have he : rowUpperDelta ν ψ (Q * B * Q) (Q * A) - rowUpperDelta ν ψ B A = ∑ j, f j := by
    change rowUpperDelta ν ψ
      (permBlock (adjSwap i) * B * permBlock (adjSwap i)) (Q * A) - _ = _
    simp only [rowUpperDelta, ← Finset.sum_sub_distrib, diag_adjSwap_conj, f, l, d, d']
  have hL : adjSwap i L = R := Equiv.swap_apply_left _ _
  have hR : adjSwap i R = L := Equiv.swap_apply_right _ _
  have h := (he.trans (sum_two_positions (letterLeft_ne_letterRight i) f hzero)).trans
    (show f L + f R = (l L - l R) ⊗ₜ[ℚ] (d' R - d L) by
      simpa only [f, hL, hR] using swap_pair_tensor (d L) (d R) (d' L) (d' R) (l L) (l R) hpair)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end Counting
