module

public import SchubertCounting.Paper.CountingRecoverLabel

/-!
# Completeness and soundness of the label recovery

For an enlarged polytope `H` and a consistent label `L`:
* `Counting.EnlargedHull.isSel_transPoint`: at costs proportional to `(W*, Ω)`, the selection
  with a priority for which a transversal `I` precedes (`Counting.Preceded`) is the transversal
  point of `I`; in particular the selections in position order
  and with `e ∉ J` first are `(k_0, 1_J)` and `(k_0 + α_e, 1_{J − j(e) + e})`.
-/

@[expose] public section

namespace Counting

open Finset

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

namespace EnlargedHull

/-- The number of classes is at most the number of positions. -/
theorem card_allowedPos_le (z : Equiv.Perm (Fin n)) : Fintype.card (AllowedPos z) ≤ numLower n :=
  Fintype.card_subtype_le _

/-- `∑_e (1_s)_e w_e = ∑_{e ∈ s} w_e`. -/
theorem sum_indicator_mul (s : Finset (LowerPos n)) (w : LowerPos n → ℚ) :
    ∑ e, ((indicator s e : ℤ) : ℚ) * w e = ∑ e ∈ s, w e := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (· ∈ s)]
  rw [sum_eq_zero (s := univ.filter (· ∉ s)) fun e he => by
    simp [indicator, (mem_filter.1 he).2], add_zero, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun e he => by simp [indicator, he]

variable (H : EnlargedHull a a' z)

/-- The points of `𝒬` lie in the box of base `N + 1`. -/
theorem inBox {p : Pt n (numParams a a' z)} (hp : p ∈ H.pts) : InBox (numLower n + 1) p := by
  obtain ⟨hk, hχ, -⟩ := H.box p hp
  refine ⟨fun i => ⟨(hk i).1, ?_⟩, hχ⟩
  have h1 := (hk i).2
  have h2 : (Fintype.card (AllowedPos z) : ℤ) ≤ numLower n := by
    exact_mod_cast card_allowedPos_le z
  push_cast
  omega

variable {L : Label n (numParams a a' z)} (hn : 0 < n) (hL : L.IsLabel z)
  (hA : IsConsistent a a' z stdWeight L)
  {ca : Fin (numParams a a' z) → ℤ} {cb : LowerPos n → ℤ}
include hn hL hA

/-- **Selection of a transversal point** at costs proportional to `(W*, Ω)`. -/
theorem isSel_transPoint {D : ℚ} (hD : 0 < D)
    (hobj : ∀ p, (ptObj ca cb p : ℚ) = D * commonVal L p) {ρ : LowerPos n → ℕ}
    (hρ : IsPriority ρ) {I : Finset (LowerPos n)} (hI : IsTransversal L I) (hP : Preceded L ρ I) :
    IsSel H.pts (numLower n + 1) ρ ca cb (transPoint a a' z stdWeight L I) := by
  have hB : 2 ≤ numLower n + 1 := by have := one_le_numLower hn; omega
  have hTI : transPoint a a' z stdWeight L I ∈ TransPts L := ⟨I, hI, rfl⟩
  have hTv := (trans_commonVal hn hL hA hTI).2
  refine isSel_of_key hB hρ (fun p hp => H.inBox hp) (H.trans_mem hn hL hA hTI)
    (fun q hq => ?_) (fun q hq hqv hne => ?_)
  · have h1 := H.base_le hn hL hA hq
    have : (ptObj ca cb (transPoint a a' z stdWeight L I) : ℚ) ≤ ptObj ca cb q := by
      rw [hobj, hobj, hTv]; exact mul_le_mul_of_nonneg_left h1 hD.le
    exact_mod_cast this
  · have hqv' : commonVal L q = commonVal L (basePt L) := by
      have : (ptObj ca cb q : ℚ) = ptObj ca cb (transPoint a a' z stdWeight L I) := by
        exact_mod_cast hqv
      rw [hobj, hobj, hTv] at this
      exact mul_left_cancel₀ hD.ne' this
    obtain ⟨s, hs, rfl⟩ := (H.eq_base_iff hn hL hA hq).1 hqv'
    have hsI : s ≠ I := fun h => hne (by rw [h])
    obtain ⟨f₀, hf₀I, hf₀s, hfirst⟩ := exists_first hP hs hsI
    refine selKey_lt_of_first hB hρ (H.inBox (H.trans_mem hn hL hA hTI)) (e₀ := f₀)
      (by simp [transPoint, indicator, hf₀I]) (by simp [transPoint, indicator, hf₀s])
      fun e he => ?_
    simp only [transPoint, indicator, hfirst e he]

end EnlargedHull

end Counting
