module

public import SchubertCounting.Paper.CountingWeights

/-! # The standard weight order on an interval block -/

@[expose] public section

namespace Counting

open LowerPos

variable {m n : ℕ}

/-- Include the lower positions of a block of size `m` beginning at index `s`. -/
def blockLowerPosition (s : ℕ) (h : s + m ≤ n) (p : WeightCoord m) : WeightCoord n :=
  WeightCoord.ofPos <| LowerPos.mk
    ⟨s + (LowerPos.row p).val, (Nat.add_lt_add_left (LowerPos.row p).isLt s).trans_le h⟩
    ⟨s + (LowerPos.col p).val, (Nat.add_lt_add_left (LowerPos.col p).isLt s).trans_le h⟩
    (Nat.add_le_add_left (LowerPos.col_le_row p) s)

/-- The included position has its row shifted by `s`. -/
@[simp] theorem blockLowerPosition_row (s : ℕ) (h : s + m ≤ n) (p : WeightCoord m) :
    (LowerPos.row (blockLowerPosition s h p)).val = s + (LowerPos.row p).val := rfl

/-- The included position has its column shifted by `s`. -/
@[simp] theorem blockLowerPosition_col (s : ℕ) (h : s + m ≤ n) (p : WeightCoord m) :
    (LowerPos.col (blockLowerPosition s h p)).val = s + (LowerPos.col p).val := rfl

/-- Translation into a consecutive block preserves the standard order of the
weight coordinates. -/
theorem blockLowerPosition_strictMono (s : ℕ) (h : s + m ≤ n) :
    StrictMono (blockLowerPosition s h : WeightCoord m → WeightCoord n) := by
  intro p q hp
  have hDiff : n - (s + (LowerPos.row p).val) < n - (s + (LowerPos.row q).val) ↔
      m - (LowerPos.row p).val < m - (LowerPos.row q).val := by
    have hp := (LowerPos.row p).isLt
    have hq := (LowerPos.row q).isLt
    omega
  simpa only [coordKey_lt_iff, coordKey, Prod.Lex.toLex_lt_toLex, toLex_inj,
    blockLowerPosition_row, blockLowerPosition_col, Nat.add_left_cancel_iff,
    Nat.add_lt_add_iff_left, hDiff] using hp

/-- Extend a weight vector by zero from a consecutive diagonal block. -/
noncomputable def blockWeightMap (s : ℕ) (h : s + m ≤ n) :
    (Fin (numLower m) → ℚ) →ₗ[ℚ] (Fin (numLower n) → ℚ) := by
  classical
  let f (v : Fin (numLower m) → ℚ) (i : Fin (numLower n)) :=
    if hi : coordIso n i ∈ Set.range (blockLowerPosition s h) then
      v ((coordIso m).symm hi.choose)
    else 0
  refine { toFun := f, map_add' := ?_, map_smul' := ?_ }
  · intro v w
    funext i
    by_cases hi : coordIso n i ∈ Set.range (blockLowerPosition s h)
    · simp only [f, dite_eq_left hi, Pi.add_apply]
    · simp only [f, dite_eq_right hi, Pi.add_apply, add_zero]
  · intro a v
    funext i
    by_cases hi : coordIso n i ∈ Set.range (blockLowerPosition s h)
    · simp only [f, dite_eq_left hi, Pi.smul_apply, RingHom.id_apply]
    · simp only [f, dite_eq_right hi, Pi.smul_apply, smul_zero]

/-- The extended weight vector agrees with `v` on the included block. -/
@[simp] theorem blockWeightMap_at (s : ℕ) (h : s + m ≤ n) (v : Fin (numLower m) → ℚ)
    (p : WeightCoord m) :
    blockWeightMap s h v ((coordIso n).symm (blockLowerPosition s h p)) =
      v ((coordIso m).symm p) := by
  classical
  have hIn : coordIso n ((coordIso n).symm (blockLowerPosition s h p)) ∈
      Set.range (blockLowerPosition s h) :=
    ⟨p, ((coordIso n).apply_symm_apply _).symm⟩
  change (if hi : coordIso n ((coordIso n).symm (blockLowerPosition s h p)) ∈
    Set.range (blockLowerPosition s h) then v ((coordIso m).symm (Classical.choose hi)) else 0) = _
  rw [dite_eq_left hIn]
  apply congrArg (v ∘ (coordIso m).symm)
  apply (blockLowerPosition_strictMono s h).injective
  exact hIn.choose_spec.trans ((coordIso n).apply_symm_apply _)

/-- The extended weight vector vanishes outside the included block. -/
theorem blockWeightMap_outside (s : ℕ) (h : s + m ≤ n) (v : Fin (numLower m) → ℚ)
    (i : Fin (numLower n)) (hi : coordIso n i ∉ Set.range (blockLowerPosition s h)) :
    blockWeightMap s h v i = 0 := by
  classical
  change (if hi : coordIso n i ∈ Set.range (blockLowerPosition s h) then
    v ((coordIso m).symm (Classical.choose hi)) else 0) = _
  rw [dite_eq_right hi]

/-- The standard weights on a diagonal block are the original standard weights
in the corresponding coordinates, extended by zero. -/
theorem stdWeight_blockLowerPosition (s : ℕ) (h : s + m ≤ n) (e : WeightCoord m) :
    stdWeight (blockLowerPosition s h e) = blockWeightMap s h (stdWeight e) := by
  classical
  funext i
  by_cases hi : coordIso n i ∈ Set.range (blockLowerPosition s h)
  · obtain ⟨p, hp⟩ := hi
    have he : i = (coordIso n).symm (blockLowerPosition s h p) := by
      rw [hp, OrderIso.symm_apply_apply]
    rw [he, blockWeightMap_at]
    simp only [stdWeight, OrderIso.apply_symm_apply, colInd, blockLowerPosition_col,
      blockLowerPosition_row, Nat.add_left_cancel_iff, Nat.add_le_add_iff_left]
  · rw [blockWeightMap_outside s h _ i hi]
    unfold stdWeight colInd
    rw [blockLowerPosition_col, blockLowerPosition_row]
    apply ite_eq_right_iff.mpr
    intro hc
    exfalso
    let p := coordIso n i
    have hpc : (LowerPos.col p).val = s + (LowerPos.col e).val := hc.1
    have hpr : (LowerPos.row p).val ≤ s + (LowerPos.row e).val := hc.2
    have hLow : (LowerPos.col p).val ≤ (LowerPos.row p).val := LowerPos.col_le_row p
    have he := (LowerPos.row e).isLt
    let q : WeightCoord m := WeightCoord.ofPos <| LowerPos.mk
      ⟨(LowerPos.row p).val - s, by omega⟩ (LowerPos.col e)
      (by change (LowerPos.col e).val ≤ (LowerPos.row p).val - s; omega)
    apply hi
    refine ⟨q, LowerPos.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change s + ((LowerPos.row p).val - s) = (LowerPos.row p).val
      omega
    · exact hpc.symm

/-- Zero extension from a consecutive diagonal block preserves strict lexical
comparison of weight vectors. -/
theorem blockWeightMap_strictMono_lex (s : ℕ) (h : s + m ≤ n)
    {v w : Fin (numLower m) → ℚ} (hlt : toLex v < toLex w) :
    toLex (blockWeightMap s h v) < toLex (blockWeightMap s h w) := by
  classical
  obtain ⟨i, hAgree, hLess⟩ := hlt
  let p := coordIso m i
  let I := (coordIso n).symm (blockLowerPosition s h p)
  refine ⟨I, ?_, ?_⟩
  · intro j hj
    by_cases hIn : coordIso n j ∈ Set.range (blockLowerPosition s h)
    · obtain ⟨q, hq⟩ := hIn
      have hJ : j = (coordIso n).symm (blockLowerPosition s h q) := by
        rw [hq, OrderIso.symm_apply_apply]
      have hOrd := (coordIso n).lt_iff_lt.mpr hj
      rw [hq.symm, show coordIso n I = blockLowerPosition s h p from
        (coordIso n).apply_symm_apply _] at hOrd
      have hqlt : (coordIso m).symm q < i := by
        rw [← (coordIso m).lt_iff_lt, OrderIso.apply_symm_apply]
        exact (blockLowerPosition_strictMono s h).lt_iff_lt.mp hOrd
      change blockWeightMap s h v j = blockWeightMap s h w j
      rw [hJ, blockWeightMap_at, blockWeightMap_at]
      exact hAgree _ hqlt
    · change blockWeightMap s h v j = blockWeightMap s h w j
      rw [blockWeightMap_outside s h v j hIn, blockWeightMap_outside s h w j hIn]
  · change blockWeightMap s h v I < blockWeightMap s h w I
    simp only [I, p, blockWeightMap_at, OrderIso.symm_apply_apply]
    exact hLess

end Counting
