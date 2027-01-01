module

public import SchubertCounting.Paper.CountingFPOptEchelonNorm
public import SchubertCounting.Paper.CountingFPNormRankBord

/-!
# Coding the bordered normalized-basis system

The new square copies the old bordered matrix at the selected output rows. Its input block
has a negative identity on the new states, and its output block copies the original output.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

/-- The stored entry of the old bordered matrix at layer `l`, row `i` and column `j`. -/
def normOldAtS (F : FieldCode) (z σ : List Bool) (m p q l i j : ℕ) : List Bool :=
  blockOf (F.w z) σ (l * ((m + p) * (m + q)) + i * (m + q) + j)

/-- One coefficient entry of the bordered normalized-basis system. -/
def echelonNormAtS (F : FieldCode) (z σ : List Bool) (R : ℕ → ℕ)
    (m p q l i j : ℕ) : List Bool :=
  if i < m then
    if j < m + q then normOldAtS F z σ m p q l i j else F.zero z
  else if i < m + q then
    if j < m + q then normOldAtS F z σ m p q l (m + R (i - m)) j
    else if l = 0 ∧ i - m = j - (m + q) then F.sub z (F.zero z) (F.one z) else F.zero z
  else if j < m then normOldAtS F z σ m p q l (m + (i - (m + q))) j else F.zero z

/-- The bordered code after adjoining the selected output equations. -/
def echelonNormSysCode (F : FieldCode) (z σ : List Bool) (R : ℕ → ℕ)
    (g m p q : ℕ) : List Bool :=
  let c := m + q + q
  let area := (m + q + p) * c
  (List.range ((2 * g + 1) * area)).flatMap fun v =>
    echelonNormAtS F z σ R m p q (v / area) (v % area / c) (v % area % c)

private theorem normOldAtS_eq (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p)) {l i j : ℕ}
    (hl : l < 2 * g + 1) (hi : i < m + p) (hj : j < m + q) :
    normOldAtS F z (sysCode F z sys) m p q l i j = F.enc z (bordAt F z sys l i j) := by
  unfold normOldAtS
  rw [Nat.add_assoc, blockOf_sysCode sys hl (mk_lt_mul hi hj),
    (FieldCode.div_mod_pos hj).1, (FieldCode.div_mod_pos hj).2]

private theorem bordAt_echelonNormSys (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    (rows : Fin q → Fin p) {R : ℕ → ℕ} (hR : ∀ t (ht : t < q), R t = (rows ⟨t, ht⟩).val)
    (l : ℕ) {i j : ℕ} (hi : i < m + q + p) (hj : j < m + q + q) :
    bordAt F z (echelonNormSys sys rows) l i j =
      if i < m then
        if j < m + q then bordAt F z sys l i j else 0
      else if i < m + q then
        if j < m + q then bordAt F z sys l (m + R (i - m)) j
        else if l = 0 ∧ i - m = j - (m + q) then -1 else 0
      else if j < m then bordAt F z sys l (m + (i - (m + q))) j else 0 := by
  rw [FPNormRank.bordAt_eq_bordL, dite_eq_left (show i < m + q + p ∧ j < m + q + q from ⟨hi, hj⟩),
    echelonNormSys, FPNormRank.bordL_reixSys, submatrix_apply]
  by_cases hi₀ : i < m
  · have hi₁ : i < m + q := by omega
    rw [ite_eq_left hi₀, FPNormRank.fsum_lt hi₁, Sum.map_inl, FPNormRank.fsum_lt hi₀]
    by_cases hj₁ : j < m + q
    · have h : i < m + p ∧ j < m + q := ⟨by omega, hj₁⟩
      rw [ite_eq_left hj₁, FPNormRank.bordAt_eq_bordL, dite_eq_left h, FPNormRank.fsum_lt hi₀,
        FPNormRank.fsum_lt hj₁, Sum.map_inl]
      cases finSumFinEquiv.symm (⟨j, hj₁⟩ : Fin (m + q)) <;>
        unfold FPNormRank.bordL <;> split_ifs <;> rfl
    · rw [ite_eq_right hj₁, FPNormRank.fsum_ge (Nat.le_of_not_gt hj₁), Sum.map_inr]
      unfold FPNormRank.bordL
      split_ifs <;> simp [LinSystem.bord₀, LinSystem.bordℓ, echelonNormBlocks]
  · rw [ite_eq_right hi₀]
    by_cases hi₁ : i < m + q
    · rw [ite_eq_left hi₁, FPNormRank.fsum_lt hi₁, Sum.map_inl, FPNormRank.fsum_ge
        (Nat.le_of_not_gt hi₀)]
      by_cases hj₁ : j < m + q
      · let r := rows ⟨i - m, by omega⟩
        have hr : R (i - m) = r.val := hR _ _
        have h : m + r.val < m + p ∧ j < m + q :=
          ⟨Nat.add_lt_add_left r.isLt m, hj₁⟩
        rw [ite_eq_left hj₁, hr, FPNormRank.bordAt_eq_bordL, dite_eq_left h,
          finSumFinEquiv_symm_natAdd' r.isLt h.1, FPNormRank.fsum_lt hj₁, Sum.map_inl]
        cases finSumFinEquiv.symm (⟨j, hj₁⟩ : Fin (m + q)) <;>
          unfold FPNormRank.bordL <;> split_ifs <;> rfl
      · rw [ite_eq_right hj₁, FPNormRank.fsum_ge (Nat.le_of_not_gt hj₁), Sum.map_inr]
        by_cases h₀ : l = 0
        · simp [FPNormRank.bordL, h₀, LinSystem.bord₀, echelonNormBlocks, Matrix.one_apply,
            apply_ite]
        · have hn : ¬ (l = 0 ∧ i - m = j - (m + q)) := fun h => h₀ h.1
          rw [ite_eq_right hn, FPNormRank.bordL, ite_eq_right h₀]
          split_ifs <;> rfl
    · rw [ite_eq_right hi₁, FPNormRank.fsum_ge (Nat.le_of_not_gt hi₁), Sum.map_inr]
      by_cases hj₀ : j < m
      · let r : Fin p := ⟨i - (m + q), by omega⟩
        have h : m + r.val < m + p ∧ j < m + q :=
          ⟨Nat.add_lt_add_left r.isLt m, by omega⟩
        have hj₁ : j < m + q := by omega
        rw [ite_eq_left hj₀, FPNormRank.bordAt_eq_bordL, dite_eq_left h,
          finSumFinEquiv_symm_natAdd' r.isLt h.1, FPNormRank.fsum_lt hj₁, Sum.map_inl,
          FPNormRank.fsum_lt hj₀]
        unfold FPNormRank.bordL
        split_ifs <;> rfl
      · rw [ite_eq_right hj₀]
        rcases Nat.lt_or_ge j (m + q) with hj₁ | hj₁
        · rw [FPNormRank.fsum_lt hj₁, Sum.map_inl, FPNormRank.fsum_ge (Nat.le_of_not_gt hj₀)]
          unfold FPNormRank.bordL
          split_ifs <;> rfl
        · rw [FPNormRank.fsum_ge hj₁, Sum.map_inr]
          unfold FPNormRank.bordL
          split_ifs <;> rfl

private theorem echelonNormAtS_eq (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    (rows : Fin q → Fin p) {R : ℕ → ℕ} (hR : ∀ t (ht : t < q), R t = (rows ⟨t, ht⟩).val)
    {l i j : ℕ} (hl : l < 2 * g + 1) (hi : i < m + q + p) (hj : j < m + q + q) :
    echelonNormAtS F z (sysCode F z sys) R m p q l i j =
      F.enc z (bordAt F z (echelonNormSys sys rows) l i j) := by
  rw [bordAt_echelonNormSys F sys rows hR l hi hj]
  unfold echelonNormAtS
  split_ifs
  · exact normOldAtS_eq F sys hl (by omega) (by omega)
  · exact F.zero_eq z
  · have hr : R (i - m) < p := by rw [hR _ (by omega)]; exact (rows _).isLt
    exact normOldAtS_eq F sys hl (by omega) (by omega)
  · rw [F.zero_eq, F.one_eq, F.sub_enc, zero_sub]
  · exact F.zero_eq z
  · exact normOldAtS_eq F sys hl (by omega) (by omega)
  · exact F.zero_eq z

/-- The coded augmentation presents the normalized-basis system with the chosen rows. -/
theorem echelonNormSysCode_eq (F : FieldCode) {z : List Bool} {g m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    (rows : Fin q → Fin p) {R : ℕ → ℕ} (hR : ∀ t (ht : t < q), R t = (rows ⟨t, ht⟩).val) :
    echelonNormSysCode F z (sysCode F z sys) R g m p q =
      sysCode F z (echelonNormSys sys rows) := by
  conv_rhs => unfold sysCode
  unfold echelonNormSysCode
  refine flatMap_range_congr fun v hv => ?_
  have ht : v % ((m + q + p) * (m + q + q)) < (m + q + p) * (m + q + q) :=
    mod_lt_of_lt_mul' hv
  exact echelonNormAtS_eq F sys rows hR (div_lt_of_lt_mul' hv)
    (div_lt_of_lt_mul' ht) (mod_lt_of_lt_mul' ht)

private theorem normOldAtS_FP (F : FieldCode) {Z S : List Bool → List Bool}
    {M P Q L I J : List Bool → ℕ} (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) (hL : UnaryFn L)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => normOldAtS F (Z w) (S w) (M w) (P w) (Q w) (L w) (I w) (J w)) ∈ FP :=
  let hc := hM.add hQ
  blockOf_mem_FP (F.w_unary.comp hZ) hS ((hL.mul ((hM.add hP).mul hc)).add (hI.mul hc) |>.add hJ)

private theorem echelonNormAtS_FP (F : FieldCode) {Z S : List Bool → List Bool}
    {M P Q L I J : List Bool → ℕ} {R : List Bool → ℕ → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) (hL : UnaryFn L)
    (hI : UnaryFn I) (hJ : UnaryFn J)
    (hR : UnaryFn fun w => R (pairFst w) (pairSnd w).length) :
    (fun w => echelonNormAtS F (Z w) (S w) (R w) (M w) (P w) (Q w) (L w) (I w) (J w)) ∈ FP := by
  have hm := hM.add hQ
  have hrow : UnaryFn fun w => R w (I w - M w) :=
    (hR.comp (mem_FP_pair id_mem_FP ((hI.sub hM).replicate_mem_FP true))).of_eq fun w => by simp
  have hz := mem_FP_comp hZ F.zero_FP
  have ho := mem_FP_comp hZ F.one_FP
  have hn := F.sub_FP hZ hz ho
  have hl := FPPred.eq hL (UnaryFn.const 0)
  have hi := FPPred.eq (hI.sub hM) (hJ.sub hm)
  have hj := FPPred.lt hJ hm
  refine FPPred.ite_mem_FP (FPPred.lt hI hM) (FPPred.ite_mem_FP hj ?_ hz)
    (FPPred.ite_mem_FP (FPPred.lt hI hm) (FPPred.ite_mem_FP hj ?_ (FPPred.ite_mem_FP
      (hl.and hi) hn hz)) (FPPred.ite_mem_FP (FPPred.lt hJ hM) ?_ hz))
  · exact normOldAtS_FP F hZ hS hM hP hQ hL hI hJ
  · exact normOldAtS_FP F hZ hS hM hP hQ hL (hM.add hrow) hJ
  · exact normOldAtS_FP F hZ hS hM hP hQ hL (hM.add (hI.sub hm)) hJ

/-- The normalized-basis augmentation is polynomial-time in the codes and unary row indices. -/
theorem echelonNormSysCode_FP (F : FieldCode) {Z S : List Bool → List Bool}
    {G M P Q : List Bool → ℕ} {R : List Bool → ℕ → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hR : UnaryFn fun w => R (pairFst w) (pairSnd w).length) :
    (fun w => echelonNormSysCode F (Z w) (S w) (R w) (G w) (M w) (P w) (Q w)) ∈ FP := by
  have hc := (hM.add hQ).add hQ
  have ha := ((hM.add hQ).add hP).mul hc
  have hb := (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)).mul ha
  have hv := UnaryFn.index.mod ha.lift
  have hR' : UnaryFn fun w => R (pairFst (pairFst w)) (pairSnd w).length :=
    (hR.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)).of_eq
      fun w => by simp
  exact flatMap_range_mem_FP' hb (echelonNormAtS_FP F (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hS) hM.lift hP.lift hQ.lift (UnaryFn.index.div ha.lift)
    (hv.div hc.lift) (hv.mod hc.lift) hR')

end Counting.OptFP
