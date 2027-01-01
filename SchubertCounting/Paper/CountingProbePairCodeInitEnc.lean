module

public import SchubertCounting.Paper.CountingProbePairCodeInit
public import SchubertCounting.Paper.CountingProbePairCodeStepEnc
public import SchubertCounting.Paper.CountingProbePairCodeInitFP
public import SchubertCounting.Paper.CountingFixedJoinZeroPencilSpec

/-!
# The start of the run on codes computes `A_0(S_X, S_Y)`, its inverse and the initial windows

* `initMatS_enc`: the code of `A_0(S_X, S_Y)` from the codes of the pencil and the probe tuples.
* `initInvertS_iff`, `initInvS_enc`: the invertibility test and the computed inverse.
* `initWindowS_enc`, `blockZeroS_iff`: the initial window and the zero test of a block.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

variable {F : FieldCode} {z : List Bool}

/-- An entry of a matrix code is the code of the entry. -/
theorem cmc_entry {m n : ℕ} {M N : Type*} (em : Fin m ≃ M) (en : Fin n ≃ N)
    (A : Matrix M N (F.K z)) (i : Fin m) (j : Fin n) :
    F.ent z (congruenceMatrixCode em en A) n i j = F.enc z (A (em i) (en j)) := by
  unfold congruenceMatrixCode
  rw [FieldCode.ent_matEnc i.isLt j.isLt]
  simp only [CanonFP.padRect, i.isLt, j.isLt, and_self, dite_true, Matrix.submatrix_apply]

private theorem enum_inl {l r i : ℕ} (hi : i < l) :
    productAffineLetterEnum l r ⟨i + 1, by omega⟩ = some (.inl ⟨i, hi⟩) := by
  rw [← productAffineLetterEnum_succ (Sum.inl ⟨i, hi⟩)]
  congr 1

private theorem enum_inr {l r j : ℕ} (hj : j < r) :
    productAffineLetterEnum l r ⟨l + 1 + j, by omega⟩ = some (.inr ⟨j, hj⟩) := by
  rw [← productAffineLetterEnum_succ (Sum.inr ⟨j, hj⟩)]
  congr 1
  ext
  simp only [Fin.val_succ, finSumFinEquiv_apply_right, Fin.val_natAdd]
  omega

private theorem pi_ff {t p q : ℕ} (i : Fin (t * p * q)) :
    ((pairIdx t p q i).1.1 : ℕ) = i / q / p := by
  simp [pairIdx, finProdFinEquiv_symm_apply, Fin.coe_divNat]

private theorem pi_fs {t p q : ℕ} (i : Fin (t * p * q)) :
    ((pairIdx t p q i).1.2 : ℕ) = i / q % p := by
  simp [pairIdx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]

private theorem pi_s {t p q : ℕ} (i : Fin (t * p * q)) :
    ((pairIdx t p q i).2 : ℕ) = i % q := by
  simp [pairIdx, finProdFinEquiv_symm_apply, Fin.coe_modNat]

private theorem sel_enc (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then F.one z else F.zero z) = F.enc z (if Q then 1 else 0) := by
  by_cases hq : Q
  · rw [ite_eq_left (h.mpr hq), ite_eq_left hq, F.one_eq]
  · rw [ite_eq_right (fun hp => hq (h.mp hp)), ite_eq_right hq, F.zero_eq]

/-- **The code of `A_0(S_X, S_Y)`** computed from the code of the pencil and the codes of the
probe tuples. -/
theorem initMatS_enc {mF mG t p q : ℕ}
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) (F.K z))
    (SX : Fin mF → Matrix (Fin p) (Fin p) (F.K z))
    (SY : Fin mG → Matrix (Fin q) (Fin q) (F.K z)) :
    initMatS F z (productAffineCode F C) (FPNormRank.subCode F z mF p SX) (FPNormRank.subCode F z
        mG q SY)
        mF mG t p q =
      congruenceMatrixCode (pairIdx t p q) (pairIdx t p q) (initMat C SX SY) := by
  unfold initMatS
  refine tblEntriesS_eq _ _ _ _ fun u v => ?_
  simp only [initEntryS]
  rw [← pi_ff u, ← pi_fs u, ← pi_s u, ← pi_ff v, ← pi_fs v, ← pi_s v]
  generalize pairIdx t p q u = a
  generalize pairIdx t p q v = b
  obtain ⟨⟨r, x⟩, y⟩ := a
  obtain ⟨⟨r', x'⟩, y'⟩ := b
  simp only [initMat, Matrix.of_apply]
  have h0 := affineCoefficientS_productAffineCode F C 0 r r'
  rw [productAffineLetterEnum_zero] at h0
  simp only [Fin.val_zero] at h0
  rw [h0, sel_enc _ (x = x' ∧ y = y') (by simp [Fin.val_inj]), F.mul_enc]
  have h1 : F.sumC z (fun i => F.mul z (F.mul z
      (affineCoefficientS F z (productAffineCode F C) t (i + 1) r r')
      (FPNormRank.ryS F z (FPNormRank.subCode F z mF p SX) p i x x'))
      (if (y : ℕ) = y' then F.one z else F.zero z)) mF =
      F.enc z (∑ i, C (some (.inl i)) r r' * SX i x x' * (if y = y' then 1 else 0)) := by
    have hs : (∑ i, C (some (.inl i)) r r' * SX i x x' * (if y = y' then 1 else 0)) =
        ∑ i ∈ Finset.range mF, (if hi : i < mF then
          C (some (.inl ⟨i, hi⟩)) r r' * SX ⟨i, hi⟩ x x' * (if y = y' then 1 else 0) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt]
    rw [hs]
    refine F.sumC_enc z fun i hi => ?_
    rw [dite_eq_left hi, affineCoefficientS_productAffineCode F C ⟨i + 1, by omega⟩ r r',
      enum_inl hi, FPNormRank.ryS_subCode SX hi x.isLt x'.isLt, sel_enc _ (y = y')
      (by simp [Fin.val_inj]), F.mul_enc, F.mul_enc]
    simp [FPNormRank.yAt, hi]
  have h2 : F.sumC z (fun j => F.mul z (F.mul z
      (affineCoefficientS F z (productAffineCode F C) t (mF + 1 + j) r r')
      (if (x : ℕ) = x' then F.one z else F.zero z))
      (FPNormRank.ryS F z (FPNormRank.subCode F z mG q SY) q j y y')) mG =
      F.enc z (∑ j, C (some (.inr j)) r r' * (if x = x' then 1 else 0) * SY j y y') := by
    have hs : (∑ j, C (some (.inr j)) r r' * (if x = x' then 1 else 0) * SY j y y') =
        ∑ j ∈ Finset.range mG, (if hj : j < mG then
          C (some (.inr ⟨j, hj⟩)) r r' * (if x = x' then 1 else 0) * SY ⟨j, hj⟩ y y' else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
    rw [hs]
    refine F.sumC_enc z fun j hj => ?_
    rw [dite_eq_left hj, affineCoefficientS_productAffineCode F C ⟨mF + 1 + j, by omega⟩ r r',
      enum_inr hj, FPNormRank.ryS_subCode SY hj y.isLt y'.isLt, sel_enc _ (x = x')
      (by simp [Fin.val_inj]), F.mul_enc, F.mul_enc]
    simp [FPNormRank.yAt, hj]
  rw [h1, h2, F.addC_enc, F.addC_enc]

variable {t p q : ℕ}

local notation "PI" => pairIdx t p q

/-- The code of the identity matrix. -/
theorem idMatS_eq : idMatS F z (t * p * q) =
    congruenceMatrixCode PI PI (1 : Matrix ((Fin t × Fin p) × Fin q) _ (F.K z)) := by
  unfold idMatS
  refine tblEntriesS_eq _ _ _ _ fun u v => sel_enc _ _ ?_
  rw [Fin.val_inj, Equiv.apply_eq_iff_eq]

/-- **The computed inverse on codes** is the code of `initInv`. -/
theorem initInvS_enc (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) (F.K z)) :
    initInvS F z (congruenceMatrixCode PI PI M) (t * p * q) =
      congruenceMatrixCode PI PI (initInv M) := by
  unfold initInvS initInv
  rw [idMatS_eq]
  exact congruenceReadS_matrix_exact F _ _ _ _ _ _ _

/-- **The invertibility test on codes**: the coded matrix has full rank exactly when it is
invertible. -/
theorem initInvertS_iff (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) (F.K z)) :
    initInvertS F z (congruenceMatrixCode PI PI M) (t * p * q) = true ↔ IsUnit M := by
  unfold initInvertS congruenceMatrixCode
  rw [decide_eq_true_eq, FieldCode.rankS_matEnc, isUnit_iff_rank_eq]
  have ht : toMat (CanonFP.padRect (M.submatrix PI PI)) (t * p * q) (t * p * q) =
      M.submatrix PI PI := by
    refine Matrix.ext fun i j => ?_
    simp [toMat, CanonFP.padRect]
  rw [ht, Matrix.rank_submatrix, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

private theorem pairIdx_block (r : Fin t) (a : Fin (p * q)) (h : r.val * (p * q) + a < t * p * q) :
    pairIdx t p q ⟨r.val * (p * q) + a, h⟩ =
      ((r, (finProdFinEquiv.symm a).1), (finProdFinEquiv.symm a).2) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 => by have := a.isLt; simp [h0] at this
  have hp : 0 < p := Nat.pos_of_ne_zero fun h0 => by have := a.isLt; simp [h0] at this
  have ha : a.val / q < p := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt (Nat.mul_comm _ _))
  have h1 : (r.val * (p * q) + a.val) / q = r.val * p + a.val / q := by
    rw [show r.val * (p * q) + a.val = a.val + r.val * p * q by ring, Nat.add_mul_div_right _ _ hq,
      Nat.add_comm]
  refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Fin.ext ?_)
  · rw [pi_ff]
    simp only
    rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]
  · rw [pi_fs]
    simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat]
    rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · rw [pi_s]
    simp only [finProdFinEquiv_symm_apply, Fin.coe_modNat]
    rw [show r.val * (p * q) + a.val = a.val + r.val * p * q by ring, Nat.add_mul_mod_self_right]

/-- **The initial window on codes** of the block `(r, c)`. -/
theorem initWindowS_enc (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q)
    (F.K z)) (k : ℕ) (r c : Fin t) :
    initWindowS F z (congruenceMatrixCode PI PI M) t p q k r c =
      coeffWindowCode F (initWindow (initBlock M r c) k) := by
  unfold initWindowS
  refine tblEntriesS_eq _ _ _ _ fun u c' => ?_
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by have := u.isLt; simp [h0] at this
  have hu : u.val / k < p * q := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (Nat.mul_comm _ _))
  have hs1 : (finProdFinEquiv.symm u).1 = ⟨u.val / k, hu⟩ := by
    ext; simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]
  have hs2 : ((finProdFinEquiv.symm u).2 : ℕ) = u.val % k := by
    simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]
  have hlt (x : Fin t) (a : ℕ) (ha : a < p * q) : x.val * (p * q) + a < t * p * q := by
    have := x.isLt
    calc x.val * (p * q) + a < x.val * (p * q) + p * q := by omega
      _ = (x.val + 1) * (p * q) := by ring
      _ ≤ t * (p * q) := Nat.mul_le_mul_right _ this
      _ = t * p * q := by ring
  simp only [initWindow, Matrix.of_apply, Equiv.refl_apply, hs1, hs2]
  split_ifs with h0
  · have e1 := cmc_entry (F := F) PI PI M ⟨r.val * (p * q) + u.val / k, hlt r _ hu⟩
      ⟨c.val * (p * q) + c'.val, hlt c _ c'.isLt⟩
    simp only at e1
    rw [e1, pairIdx_block r ⟨u.val / k, hu⟩, pairIdx_block c c']
    rfl
  · rw [F.zero_eq]

/-- **The zero test of a block on codes.** -/
theorem blockZeroS_iff (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q)
    (F.K z)) (r c : Fin t) :
    blockZeroS F z (congruenceMatrixCode PI PI M) t p q r c = true ↔ initBlock M r c = 0 := by
  unfold blockZeroS
  rw [decide_eq_true_eq, initWindowS_enc, coeffWindowLeadS_eq, tblLead]
  constructor
  · intro h
    have hn : ¬ ∃ j < 1, ¬ ∀ a < p * q, ∀ b < p * q,
        tblAt (initWindow (initBlock M r c) 1) a j b = 0 := by
      rw [← firstIdx_lt_iff, h]
      exact lt_irrefl 1
    have h0 : ∀ a < p * q, ∀ b < p * q, tblAt (initWindow (initBlock M r c) 1) a 0 b = 0 := by
      by_contra hc
      exact hn ⟨0, Nat.one_pos, hc⟩
    funext x y
    have := h0 (finProdFinEquiv x) (finProdFinEquiv x).isLt (finProdFinEquiv y)
      (finProdFinEquiv y).isLt
    rw [tblAt, dite_eq_left ⟨(finProdFinEquiv x).isLt, Nat.one_pos, (finProdFinEquiv y).isLt⟩]
      at this
    simpa only [initWindow, Matrix.of_apply, Fin.eta, Equiv.symm_apply_apply, Fin.val_mk,
      ↓reduceIte, Matrix.zero_apply] using this
  · intro h
    refine le_antisymm firstIdx_le (Nat.not_lt.mp fun hlt => ?_)
    obtain ⟨j, hj, hne⟩ := firstIdx_lt_iff.mp hlt
    refine hne fun a ha b hb => ?_
    simp [tblAt, initWindow, h, ha, hb, hj]

end Counting.ProbePair
