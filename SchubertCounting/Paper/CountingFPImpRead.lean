module

public import SchubertCounting.Paper.CountingFPImpProg

/-!
# Reading the endpoints of the chains

The image of the kernel of the chain equations under the reading row is the sum of the
images of the endpoint spaces. Its dimension is the increase in rank from adding that row.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] {J : Type*}
  (M : Matrix τ σ R) (Δ : J → Matrix τ σ R) {r N : ℕ} (L : Fin r → List J × Option J)
  (hL : ∀ i, (L i).1.length < N)

/-- The reading row applies each reading map to the final slot and sums the results. -/
theorem ptRow_mulVec_last (X : Option (Fin r × Fin N) × σ → R) :
    ptRow M Δ N L *ᵥ X =
      ∑ i, ptMat M Δ (L i).2 *ᵥ (fun s => X (some (i, ⟨(L i).1.length, hL i⟩), s)) := by
  funext t
  rw [ptRow_mulVec, Fintype.sum_option, Finset.sum_apply]
  simp only [progBlk, eq_self, true_and, zero_mulVec, Pi.zero_apply, zero_add,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (⟨(L i).1.length, hL i⟩ : Fin N)]
  · simp
  · intro q _ hne
    rw [ite_eq_right (fun h => hne (Fin.ext h)), zero_mulVec, Pi.zero_apply]
  · simp

include hL in
/-- A solution of the chain equations ends at a point of each corresponding chain space. -/
theorem slotSeq_mem_chainSub {X : Option (Fin r × Fin N) × σ → R}
    (hX : X ∈ rightKer (progMat M Δ N L false)) (i : Fin r) :
    slotSeq X i (L i).1.length ∈ chainSub M Δ (L i).1 := by
  have hchain := (mem_rightKer_progMat_false M Δ L X).1 hX i
  refine (mem_chainSub_iff_seq M Δ).2 ⟨slotSeq X i, ?_, ?_, rfl⟩
  · have hz : 0 < N := (Nat.zero_le _).trans_lt (hL i)
    have e := hchain ⟨0, hz⟩
    rw [sum_chainBlk] at e
    simpa only [Fin.val_mk, Nat.zero_le, ite_true, lt_irrefl, dite_false, add_zero,
      slotSeq, dite_eq_left hz] using e
  · intro p j hp
    have hpLen : p < (L i).1.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by simpa only [List.length_reverse] using Nat.le_of_not_gt hn)]
        at hp
      cases hp
    have hn : p + 1 < N := (Nat.succ_le_of_lt hpLen).trans_lt (hL i)
    have hpN : p < N := hpLen.trans (hL i)
    have e := hchain ⟨p + 1, hn⟩
    rw [sum_chainBlk] at e
    simpa only [Fin.val_mk, ite_eq_left (Nat.succ_le_of_lt hpLen), dite_eq_left (Nat.succ_pos p),
      Nat.add_sub_cancel, hp, Option.elim_some, ← sub_eq_add_neg, sub_eq_zero,
      slotSeq, dite_eq_left hn, dite_eq_left hpN] using e

private def chainSlots (i : Fin r) (xs : ℕ → σ → R) :
    Option (Fin r × Fin N) × σ → R
  | (some (k, q), s) => if i = k then xs q s else 0
  | (none, _) => 0

private theorem chainSlots_mem_rightKer (i : Fin r) {xs : ℕ → σ → R}
    (h0 : M *ᵥ xs 0 = 0)
    (hs : ∀ p j, (L i).1.reverse[p]? = some j → M *ᵥ xs (p + 1) = Δ j *ᵥ xs p) :
    chainSlots (N := N) i xs ∈ rightKer (progMat M Δ N L false) := by
  refine (mem_rightKer_progMat_false M Δ L _).2 ?_
  intro k q
  by_cases hki : i = k
  · subst k
    simp only [chainSlots, ite_true]
    rw [sum_chainBlk]
    split_ifs with hq hq'
    · have hp : (q : ℕ) - 1 < (L i).1.reverse.length := by
        rw [List.length_reverse]
        omega
      rw [List.getElem?_eq_getElem hp, Option.elim_some]
      have hx := hs (q - 1) (L i).1.reverse[(q : ℕ) - 1] (List.getElem?_eq_getElem hp)
      rw [show (q : ℕ) - 1 + 1 = q by omega] at hx
      rw [hx, add_neg_cancel]
    · have hq0 : (q : ℕ) = 0 := by omega
      rw [hq0, h0, add_zero]
    · rfl
  · simp only [chainSlots, hki, ite_false]
    change (∑ q', chainBlk M Δ (L k).1 q q' *ᵥ (0 : σ → R)) = 0
    simp

/-- **The read space is the sum of the images of the endpoint spaces.** -/
theorem map_rightKer_progMat (M : Matrix τ σ R) (Δ : J → Matrix τ σ R)
    (L : Fin r → List J × Option J) (hL : ∀ i, (L i).1.length < N) :
    (rightKer (progMat M Δ N L false)).map (mulVecRight (ptRow M Δ N L)) =
      ⨆ i, (chainSub M Δ (L i).1).map (mulVecRight (ptMat M Δ (L i).2)) := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    rw [mulVecRight_apply, ptRow_mulVec_last M Δ L hL]
    refine Submodule.sum_mem _ fun i _ => le_iSup
      (fun k => (chainSub M Δ (L k).1).map (mulVecRight (ptMat M Δ (L k).2))) i ?_
    have hx := slotSeq_mem_chainSub M Δ L hL hX i
    exact ⟨_, hx, by simp only [mulVecRight_apply, slotSeq, dite_eq_left (hL i)]⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨xs, h0, hs, hl⟩ := (mem_chainSub_iff_seq M Δ).1 hx
    refine ⟨chainSlots i xs, chainSlots_mem_rightKer M Δ L i h0 hs, ?_⟩
    simp only [mulVecRight_apply, ptRow_mulVec_last M Δ L hL]
    rw [Finset.sum_eq_single i]
    · simp [chainSlots, hl]
    · intro k _ hk
      simp only [chainSlots, Ne.symm hk, ite_false]
      exact Matrix.mulVec_zero _
    · simp

include hL in
/-- **The increase in rank from the reading row is the dimension of the sum of read spaces.** -/
theorem rightRank_progMat :
    rightRank (progMat M Δ N L true) = rightRank (progMat M Δ N L false) +
      finrank Rᵐᵒᵖ ((⨆ i, (chainSub M Δ (L i).1).map (mulVecRight (ptMat M Δ (L i).2))) :
        Submodule Rᵐᵒᵖ (τ → R)) := by
  rw [rightRank_progMat_true, map_rightKer_progMat M Δ L hL]

end FPNormRank

end Counting
