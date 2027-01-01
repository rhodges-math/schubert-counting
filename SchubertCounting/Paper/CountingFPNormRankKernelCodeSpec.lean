module

public import SchubertCounting.Paper.CountingFPNormRankKernelSys
public import SchubertCounting.Paper.CountingFPNormRankKernelCode

/-!
# Correctness of the kernel projector code

The numbered square and its bordered matrices agree with the coordinate copies used by
the bit-string construction.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open Matrix SkewFields FPLinearAlgebra LinearProgramming SkewFP

private def kernelBordIndex (m r q : ℕ) (i : Fin (m + r + q + q)) :
    ((Fin m ⊕ Fin r) ⊕ Fin q) ⊕ Fin q :=
  Sum.map (kernelIndex m r q) id (finSumFinEquiv.symm i)

private theorem kernelBordIndex₀ {m r q i : ℕ} (hi : i < m + r + q + q) (h : i < m) :
    kernelBordIndex m r q ⟨i, hi⟩ = .inl (.inl (.inl ⟨i, h⟩)) := by
  unfold kernelBordIndex kernelIndex
  rw [fsum_lt (by omega : i < m + r + q), Sum.map_inl, Equiv.trans_apply,
    fsum_lt (by omega : i < m + r), Equiv.sumCongr_apply, Sum.map_inl, fsum_lt h]

private theorem kernelBordIndex₁ {m r q i : ℕ} (hi : i < m + r + q + q)
    (hl : m ≤ i) (hu : i < m + r) :
    kernelBordIndex m r q ⟨i, hi⟩ = .inl (.inl (.inr ⟨i - m, by omega⟩)) := by
  unfold kernelBordIndex kernelIndex
  rw [fsum_lt (by omega : i < m + r + q), Sum.map_inl, Equiv.trans_apply,
    fsum_lt hu, Equiv.sumCongr_apply, Sum.map_inl, fsum_ge hl]

private theorem kernelBordIndex₂ {m r q i : ℕ} (hi : i < m + r + q + q)
    (hl : m + r ≤ i) (hu : i < m + r + q) :
    kernelBordIndex m r q ⟨i, hi⟩ = .inl (.inr ⟨i - (m + r), by omega⟩) := by
  unfold kernelBordIndex kernelIndex
  rw [fsum_lt hu, Sum.map_inl, Equiv.trans_apply, fsum_ge hl]
  rfl

private theorem kernelBordIndex₃ {m r q i : ℕ} (hi : i < m + r + q + q)
    (hl : m + r + q ≤ i) :
    kernelBordIndex m r q ⟨i, hi⟩ = .inr ⟨i - (m + r + q), by omega⟩ := by
  unfold kernelBordIndex
  rw [fsum_ge hl, Sum.map_inr]
  rfl

variable (F : FieldCode) {z : List Bool} {g m p q r : ℕ}
  (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
  (R : Fin r → Fin p) (S : Fin r → Fin q)
  {R' S' : ℕ → ℕ}
  (hR : ∀ t (ht : t < r), R' t = (R ⟨t, ht⟩).val)
  (hS : ∀ t (ht : t < r), S' t = (S ⟨t, ht⟩).val)

include hR hS in
private theorem bordAt_kernelLin (l : ℕ) {i j : ℕ} (hi : i < m + r + q + q)
    (hj : j < m + r + q + q) :
    bordAt F z (kernelLin sys R S) l i j =
      kernelBorderAt (bordAt F z sys l) 0 1 (-1) R' S' m q r l i j := by
  rw [bordAt_eq_bordL, dite_eq_left (show i < m + r + q + q ∧ j < m + r + q + q from ⟨hi, hj⟩),
    kernelLin, bordL_reixSys, submatrix_apply]
  change bordL (kernelLinBlocks sys R S) l (kernelBordIndex m r q ⟨i, hi⟩)
    (kernelBordIndex m r q ⟨j, hj⟩) = _
  unfold kernelBorderAt
  by_cases hm : i < m
  · rw [ite_eq_left hm, kernelBordIndex₀ hi hm]
    by_cases hn : j < m
    · have hValid : i < m + p ∧ j < m + q := ⟨by omega, by omega⟩
      rw [ite_eq_left hn, kernelBordIndex₀ hj hn, bordAt_eq_bordL, dite_eq_left hValid,
        fsum_lt hm, fsum_lt hn]
      unfold bordL
      split_ifs <;> rfl
    · rw [ite_eq_right hn]
      by_cases ht : j < m + r
      · let c := S ⟨j - m, by omega⟩
        have hc : S' (j - m) = c.val := hS _ _
        have hValid : i < m + p ∧ m + c.val < m + q :=
          ⟨by omega, Nat.add_lt_add_left c.isLt m⟩
        rw [ite_eq_left ht, kernelBordIndex₁ hj (by omega) ht, hc, bordAt_eq_bordL,
          dite_eq_left hValid, fsum_lt hm, finSumFinEquiv_symm_natAdd' c.isLt hValid.2]
        unfold bordL
        split_ifs <;> rfl
      · rw [ite_eq_right ht]
        by_cases hk : j < m + r + q
        · let c : Fin q := ⟨j - (m + r), by omega⟩
          have hValid : i < m + p ∧ m + c.val < m + q :=
            ⟨by omega, Nat.add_lt_add_left c.isLt m⟩
          rw [ite_eq_left hk, kernelBordIndex₂ hj (by omega) hk]
          change _ = bordAt F z sys l i (m + c.val)
          rw [bordAt_eq_bordL, dite_eq_left hValid, fsum_lt hm,
            finSumFinEquiv_symm_natAdd' c.isLt hValid.2]
          unfold bordL
          split_ifs <;> rfl
        · rw [ite_eq_right hk, kernelBordIndex₃ hj (by omega)]
          unfold bordL
          split_ifs <;> simp [LinSystem.bord₀, LinSystem.bordℓ, kernelLinBlocks]
  · rw [ite_eq_right hm]
    by_cases ht : i < m + r
    · rw [ite_eq_left ht, kernelBordIndex₁ hi (by omega) ht]
      by_cases hn : j < m
      · let b := R ⟨i - m, by omega⟩
        have hb : R' (i - m) = b.val := hR _ _
        have hValid : m + b.val < m + p ∧ j < m + q :=
          ⟨Nat.add_lt_add_left b.isLt m, by omega⟩
        rw [ite_eq_left hn, kernelBordIndex₀ hj hn, hb, bordAt_eq_bordL, dite_eq_left hValid,
          finSumFinEquiv_symm_natAdd' b.isLt hValid.1, fsum_lt hn]
        unfold bordL
        split_ifs <;> rfl
      · rw [ite_eq_right hn]
        rcases lt_or_ge j (m + r) with hlt | hge
        · rw [kernelBordIndex₁ hj (by omega) hlt]
          unfold bordL
          split_ifs <;> rfl
        · rcases lt_or_ge j (m + r + q) with hlt | hge
          · rw [kernelBordIndex₂ hj (by omega) hlt]
            unfold bordL
            split_ifs <;> rfl
          · rw [kernelBordIndex₃ hj hge]
            unfold bordL
            split_ifs <;> simp [LinSystem.bord₀, LinSystem.bordℓ, kernelLinBlocks]
    · rw [ite_eq_right ht]
      by_cases hk : i < m + r + q
      · rw [ite_eq_left hk, kernelBordIndex₂ hi (by omega) hk]
        by_cases hn : j < m + r
        · rw [ite_eq_left hn]
          by_cases hz : j < m
          · rw [kernelBordIndex₀ hj hz]
            unfold bordL
            split_ifs <;> rfl
          · rw [kernelBordIndex₁ hj (by omega) hn]
            unfold bordL
            split_ifs <;> rfl
        · rw [ite_eq_right hn]
          by_cases hz : j < m + r + q
          · rw [ite_eq_left hz, kernelBordIndex₂ hj (by omega) hz]
            have hEq : i - (m + r) = j - (m + r) ↔ i = j := by omega
            by_cases hl : l = 0
            · simp [bordL, hl, LinSystem.bord₀, kernelLinBlocks, Matrix.one_apply, Fin.ext_iff,
                hEq]
            · have hn' : ¬ (l = 0 ∧ i = j) := fun e => hl e.1
              rw [bordL, ite_eq_right hl, ite_eq_right hn']
              split_ifs <;> rfl
          · rw [ite_eq_right hz, kernelBordIndex₃ hj (by omega)]
            by_cases hl : l = 0
            · simp [bordL, hl, LinSystem.bord₀, kernelLinBlocks, Matrix.one_apply, Fin.ext_iff,
                apply_ite]
            · have hn' : ¬ (l = 0 ∧ i - (m + r) = j - (m + r + q)) := fun e => hl e.1
              rw [bordL, ite_eq_right hl, ite_eq_right hn']
              split_ifs <;> rfl
      · rw [ite_eq_right hk, kernelBordIndex₃ hi (by omega)]
        by_cases hn : j < m
        · rw [ite_eq_left hn, kernelBordIndex₀ hj hn]
          unfold bordL
          split_ifs <;> rfl
        · rw [ite_eq_right hn]
          by_cases hc : j < m + r
          · rw [ite_eq_left hc, kernelBordIndex₁ hj (by omega) hc, hS _ (by omega)]
            by_cases hl : l = 0
            · simp [bordL, hl, LinSystem.bord₀, kernelLinBlocks, pivotInject, Matrix.one_apply,
                Fin.ext_iff]
            · have hn' : ¬ (l = 0 ∧ i - (m + r + q) = (S ⟨j - m, by omega⟩).val) := fun e => hl e.1
              rw [bordL, ite_eq_right hl, ite_eq_right hn']
              split_ifs <;> rfl
          · rw [ite_eq_right hc]
            by_cases hz : j < m + r + q
            · rw [ite_eq_left hz, kernelBordIndex₂ hj (by omega) hz]
              by_cases hl : l = 0
              · simp [bordL, hl, LinSystem.bord₀, kernelLinBlocks, Matrix.one_apply, Fin.ext_iff]
              · have hn' : ¬ (l = 0 ∧ i - (m + r + q) = j - (m + r)) := fun e => hl e.1
                rw [bordL, ite_eq_right hl, ite_eq_right hn']
                split_ifs <;> rfl
            · rw [ite_eq_right hz, kernelBordIndex₃ hj (by omega)]
              unfold bordL
              split_ifs <;> rfl

private theorem kernelOldAtS_eq {l i j : ℕ} (hl : l < 2 * g + 1) (hi : i < m + p)
    (hj : j < m + q) :
    kernelOldAtS F z (sysCode F z sys) m p q l i j = F.enc z (bordAt F z sys l i j) := by
  unfold kernelOldAtS
  rw [blockOf_sysCode sys hl (mk_lt_mul hi hj), (FieldCode.div_mod_pos hj).1,
    (FieldCode.div_mod_pos hj).2]

include hR hS in
private theorem kernelLinAtS_eq {l i j : ℕ} (hl : l < 2 * g + 1) (hi : i < m + r + q + q)
    (hj : j < m + r + q + q) :
    kernelLinAtS F z (sysCode F z sys) R' S' m p q r l i j =
      F.enc z (bordAt F z (kernelLin sys R S) l i j) := by
  rw [bordAt_kernelLin F sys R S hR hS l hi hj]
  dsimp only [kernelLinAtS, kernelBorderAt]
  split_ifs
  all_goals
    first
    | exact F.zero_eq z
    | exact F.one_eq z
    | rw [F.one_eq, F.negC_enc]
    | apply kernelOldAtS_eq F sys hl <;> omega
    | have hb : R' (i - m) < p := by rw [hR _ (by omega)]; exact (R _).isLt
      apply kernelOldAtS_eq F sys hl <;> omega
    | have hb : S' (j - m) < q := by rw [hS _ (by omega)]; exact (S _).isLt
      apply kernelOldAtS_eq F sys hl <;> omega

/-- The coded generator of the pivot kernel system presents the affine projector. -/
theorem kernelLinS_eq (hR : ∀ t (ht : t < r), R' t = (R ⟨t, ht⟩).val)
    (hS : ∀ t (ht : t < r), S' t = (S ⟨t, ht⟩).val) :
    kernelLinS F z (sysCode F z sys) R' S' g m p q r = sysCode F z (kernelLin sys R S) := by
  conv_rhs => unfold sysCode
  unfold kernelLinS
  refine flatMap_range_congr fun v hv => ?_
  exact kernelLinAtS_eq F sys R S hR hS (div_lt_of_lt_mul' hv)
    (div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv)) (mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv))

end FPNormRank

end Counting

