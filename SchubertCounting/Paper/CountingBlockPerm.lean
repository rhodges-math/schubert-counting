module

public import SchubertCounting.SchubertPolynomials.Products.BlockSum
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Permutations on consecutive disjoint blocks -/

@[expose] public section

namespace Counting

open FinitaryPerm

/-- The block sum acts as `u` on the initial interval and `v` on
the following interval. -/
def blockSumPerm {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr u v)

/-- The block sum acts as `u` on the initial interval. -/
@[simp] theorem blockSumPerm_left {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n))
    (i : Fin m) : blockSumPerm u v (Fin.castAdd n i) = Fin.castAdd n (u i) := by
  change finSumFinEquiv ((Equiv.sumCongr u v) (finSumFinEquiv.symm (Fin.castAdd n i))) = _
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  rfl

/-- The block sum acts as `v` on the following interval. -/
@[simp] theorem blockSumPerm_right {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n))
    (i : Fin n) : blockSumPerm u v (Fin.natAdd m i) = Fin.natAdd m (v i) := by
  change finSumFinEquiv ((Equiv.sumCongr u v) (finSumFinEquiv.symm (Fin.natAdd m i))) = _
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
  rfl

/-- A positive index in a block with `m` preceding positions. -/
def blockPosition (m : ℕ) (i : ℕ+) : ℕ+ :=
  ⟨m + i.val, Nat.add_pos_right _ (PNat.pos i)⟩

/-- The position `i` of the block after `m` preceding positions is `m + i`. -/
@[simp] theorem blockPosition_val (m : ℕ) (i : ℕ+) : (blockPosition m i : ℕ) = m + (i : ℕ) :=
  rfl

/-- Every block position lies after the `m` preceding positions. -/
theorem lt_blockPosition (m : ℕ) (i : ℕ+) : m < (blockPosition m i : ℕ) := by
  have hi := PNat.pos i
  simp only [blockPosition_val]
  omega

/-- Block positions are ordered as their indices. -/
theorem blockPosition_lt_iff (m : ℕ) (i j : ℕ+) :
    blockPosition m i < blockPosition m j ↔ i < j := by
  change m + i.val < m + j.val ↔ i.val < j.val
  omega

/-- Distinct indices give distinct block positions. -/
theorem blockPosition_injective (m : ℕ) : Function.Injective (blockPosition m) := by
  intro i j h
  apply PNat.eq
  have he := congrArg PNat.val h
  change m + i.val = m + j.val at he
  omega

/-- The block position of `i + 1` follows that of `i`. -/
@[simp] theorem blockPosition_add_one (m : ℕ) (i : ℕ+) :
    blockPosition m (i + 1) = blockPosition m i + 1 := by
  apply PNat.eq
  change m + (i.val + 1) = m + i.val + 1
  omega

/-- Positive indices are increasingly identified with the suffix after a cut. -/
def blockSuffix (m : ℕ) : ℕ+ ≃ {j : ℕ+ // m < (j : ℕ)} where
  toFun i := ⟨blockPosition m i, lt_blockPosition m i⟩
  invFun j := ⟨j.val.val - m, Nat.sub_pos_of_lt j.property⟩
  left_inv i := by
    apply PNat.eq
    change m + i.val - m = i.val
    omega
  right_inv j := by
    apply Subtype.ext
    apply PNat.eq
    change m + (j.val.val - m) = j.val.val
    have hj := j.property
    omega

/-- Every position after the first `m` is a block position. -/
theorem exists_blockPosition {m : ℕ} {j : ℕ+} (hj : m < (j : ℕ)) :
    ∃ i, blockPosition m i = j := by
  obtain ⟨i, hi⟩ := (blockSuffix m).surjective ⟨j, hj⟩
  exact ⟨i, congrArg Subtype.val hi⟩

open Classical in
/-- The permutation of `ℕ+` that fixes the first `m` positions and acts by `w` on the block
positions after them. -/
noncomputable def shiftPermEquiv (m : ℕ) (w : FinitaryPerm ℕ+) : Equiv.Perm ℕ+ :=
  Equiv.Perm.ofSubtype ((blockSuffix m).permCongr w.val)

open Classical in
private theorem shiftPermEquiv_below (m : ℕ) (w : FinitaryPerm ℕ+) {j : ℕ+} (hj : (j : ℕ) ≤ m) :
    shiftPermEquiv m w j = j :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_lt_of_ge hj)

open Classical in
private theorem shiftPermEquiv_at (m : ℕ) (w : FinitaryPerm ℕ+) (i : ℕ+) :
    shiftPermEquiv m w (blockPosition m i) = blockPosition m (w i) := by
  change Equiv.Perm.ofSubtype ((blockSuffix m).permCongr w.val) (blockSuffix m i).val = _
  rw [Equiv.Perm.ofSubtype_apply_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Shift a finitary permutation past an initial interval of fixed positions. -/
noncomputable def shiftBlockPerm (m : ℕ) (w : FinitaryPerm ℕ+) : FinitaryPerm ℕ+ :=
  FinitaryPerm.ofPerm (shiftPermEquiv m w) (by
    apply (w.finite_movedSet.image (blockPosition m)).subset
    intro j hj
    by_cases h : (j : ℕ) ≤ m
    · exact (hj (shiftPermEquiv_below m w h)).elim
    · obtain ⟨i, rfl⟩ := exists_blockPosition (lt_of_not_ge h)
      exact ⟨i, fun hf => hj ((shiftPermEquiv_at m w i).trans (congrArg (blockPosition m) hf)),
        rfl⟩)

/-- The shifted permutation fixes the first `m` positions. -/
theorem shiftBlockPerm_below (m : ℕ) (w : FinitaryPerm ℕ+) {j : ℕ+} (hj : (j : ℕ) ≤ m) :
    shiftBlockPerm m w j = j :=
  shiftPermEquiv_below m w hj

/-- The shifted permutation acts on block positions as `w` on their indices. -/
@[simp] theorem shiftBlockPerm_at (m : ℕ) (w : FinitaryPerm ℕ+) (i : ℕ+) :
    shiftBlockPerm m w (blockPosition m i) = blockPosition m (w i) :=
  shiftPermEquiv_at m w i

/-- The shifted permutation preserves the positions after the first `m`. -/
theorem shiftBlockPerm_above (m : ℕ) (w : FinitaryPerm ℕ+) {j : ℕ+} (hj : m < (j : ℕ)) :
    m < (shiftBlockPerm m w j : ℕ) := by
  obtain ⟨i, rfl⟩ := exists_blockPosition hj
  rw [shiftBlockPerm_at]
  exact lt_blockPosition m (w i)

/-- If `w` is supported on the first `n` positions, its shift is supported on the first `m + n`. -/
theorem shiftBlockPerm_supported {n : ℕ} {w : FinitaryPerm ℕ+} (m : ℕ) (hw : IsSupported n w) :
    IsSupported (m + n) (shiftBlockPerm m w) := by
  intro j hj
  obtain ⟨i, rfl⟩ := exists_blockPosition (show m < (j : ℕ) by omega)
  rw [shiftBlockPerm_at, hw]
  rw [blockPosition_val] at hj
  omega

/-- The shift of the identity is the identity. -/
@[simp] theorem shiftBlockPerm_one (m : ℕ) : shiftBlockPerm m 1 = 1 := by
  apply FinitaryPerm.ext
  intro j
  by_cases hj : (j : ℕ) ≤ m
  · exact shiftBlockPerm_below m 1 hj
  · obtain ⟨i, rfl⟩ := exists_blockPosition (lt_of_not_ge hj)
    simp

/-- Shifting is multiplicative. -/
@[simp] theorem shiftBlockPerm_mul (m : ℕ) (w v : FinitaryPerm ℕ+) :
    shiftBlockPerm m (w * v) = shiftBlockPerm m w * shiftBlockPerm m v := by
  apply FinitaryPerm.ext
  intro j
  by_cases hj : (j : ℕ) ≤ m
  · rw [shiftBlockPerm_below m _ hj, FinitaryPerm.mul_apply,
      shiftBlockPerm_below m v hj, shiftBlockPerm_below m w hj]
  · obtain ⟨i, rfl⟩ := exists_blockPosition (lt_of_not_ge hj)
    simp

/-- The shift of the simple transposition `s_i` is the simple transposition at the block
position of `i`. -/
@[simp] theorem shiftBlockPerm_simple (m : ℕ) (i : ℕ+) :
    shiftBlockPerm m (simpleTransposition i) = simpleTransposition (blockPosition m i) := by
  apply FinitaryPerm.ext
  intro j
  by_cases hj : (j : ℕ) ≤ m
  · rw [shiftBlockPerm_below m _ hj, simpleTransposition]
    symm
    apply swap_apply_of_ne
    · intro he
      exact (not_lt_of_ge hj) (he ▸ lt_blockPosition m i)
    · intro he
      rw [← blockPosition_add_one] at he
      exact (not_lt_of_ge hj) (he ▸ lt_blockPosition m (i + 1))
  · obtain ⟨k, rfl⟩ := exists_blockPosition (lt_of_not_ge hj)
    rw [shiftBlockPerm_at, simpleTransposition, simpleTransposition, ← blockPosition_add_one]
    exact (blockPosition_injective m).map_swap i (i + 1) k

/-- Shifting preserves the length. -/
@[simp] theorem shiftBlockPerm_length (m : ℕ) (w : FinitaryPerm ℕ+) :
    (shiftBlockPerm m w).length = w.length := by
  classical
  unfold FinitaryPerm.length
  symm
  refine Finset.card_bij (fun p _ => (blockPosition m p.1, blockPosition m p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    rw [mem_inversionSet, shiftBlockPerm_at, shiftBlockPerm_at, blockPosition_lt_iff,
      blockPosition_lt_iff]
    exact (mem_inversionSet w _ _).mp h
  · rintro ⟨i, j⟩ _ ⟨k, l⟩ _ h
    exact Prod.ext (blockPosition_injective m (congrArg Prod.fst h))
      (blockPosition_injective m (congrArg Prod.snd h))
  · rintro ⟨i, j⟩ h
    obtain ⟨hij, hval⟩ := (mem_inversionSet (shiftBlockPerm m w) i j).mp h
    have hi : m < i.val := by
      by_contra! hc
      rw [shiftBlockPerm_below m w hc] at hval
      by_cases hj : j.val ≤ m
      · rw [shiftBlockPerm_below m w hj] at hval
        exact (not_lt_of_ge hij.le) hval
      · exact (not_lt_of_ge (hc.trans (shiftBlockPerm_above m w (lt_of_not_ge hj)).le)) hval
    have hj : m < j.val := hi.trans (show i.val < j.val from hij)
    obtain ⟨i, rfl⟩ := exists_blockPosition hi
    obtain ⟨j, rfl⟩ := exists_blockPosition hj
    rw [shiftBlockPerm_at, shiftBlockPerm_at] at hval
    exact ⟨(i, j), (mem_inversionSet w i j).mpr
      ⟨(blockPosition_lt_iff _ _ _).mp hij, (blockPosition_lt_iff _ _ _).mp hval⟩, rfl⟩

/-- The shift of a word product is the product of the shifted word. -/
theorem shiftBlockPerm_word (m : ℕ) (word : List ℕ+) :
    shiftBlockPerm m (wordProduct word) = wordProduct (word.map (blockPosition m)) := by
  induction word with
  | nil => simp
  | cons i word ih => simp [ih]

/-- The finite block sum agrees with the product of the two finitary extensions
after shifting the second extension. -/
theorem ofFinite_blockSumPerm {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    ofFinite (m + n) (blockSumPerm u v) = ofFinite m u * shiftBlockPerm m (ofFinite n v) := by
  apply FinitaryPerm.ext
  intro j
  by_cases hj : (j : ℕ) ≤ m + n
  · obtain ⟨a, ha⟩ := (positiveIndex (m + n)).surjective ⟨j, hj⟩
    have hPos : (positiveIndex (m + n) a).val = j := congrArg Subtype.val ha
    rw [← hPos, ofFinite_apply_position, FinitaryPerm.mul_apply]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a
    · rw [finSumFinEquiv_apply_left, blockSumPerm_left]
      have h (i : Fin m) :
          (positiveIndex (m + n) (Fin.castAdd n i)).val = (positiveIndex m i).val := rfl
      rw [h, h, shiftBlockPerm_below _ _ (positiveIndex m i).property, ofFinite_apply_position]
    · rw [finSumFinEquiv_apply_right, blockSumPerm_right]
      have h (i : Fin n) : (positiveIndex (m + n) (Fin.natAdd m i)).val =
          blockPosition m (positiveIndex n i).val := by
        apply PNat.eq
        simp only [blockPosition_val, positiveIndex_val, Fin.val_natAdd]
        omega
      rw [h, h, shiftBlockPerm_at, ofFinite_apply_position,
        ofFinite_apply_above _ _ _ (lt_blockPosition _ _)]
  · rw [ofFinite_apply_above _ _ _ (lt_of_not_ge hj), FinitaryPerm.mul_apply,
      shiftBlockPerm_supported m (isSupported_ofFinite n v) j (lt_of_not_ge hj),
      ofFinite_apply_above _ _ _ (show m < (j : ℕ) by omega)]

/-- A permutation of the initial interval and a shifted permutation have independent
inversion sets, so their lengths add. -/
theorem length_mul_shiftBlockPerm {m : ℕ} {u : FinitaryPerm ℕ+} (hu : IsSupported m u)
    (v : FinitaryPerm ℕ+) : (u * shiftBlockPerm m v).length = u.length + v.length := by
  classical
  let V := shiftBlockPerm m v
  have hDisj : Disjoint u.inversionSet V.inversionSet := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨i, j⟩ hi hj
    obtain ⟨hij, huv⟩ := (mem_inversionSet u i j).mp hi
    have hJ : j.val ≤ m := by
      by_contra! he
      exact not_lt_of_gt (hu.isRecord_above he i hij) huv
    have hI : i.val ≤ m := (show i.val < j.val from hij).le.trans hJ
    have hV := ((mem_inversionSet V i j).mp hj).2
    change shiftBlockPerm m v j < shiftBlockPerm m v i at hV
    rw [shiftBlockPerm_below m v hJ, shiftBlockPerm_below m v hI] at hV
    exact (not_lt_of_ge hij.le) hV
  have hUnion : (u * V).inversionSet = u.inversionSet ∪ V.inversionSet := by
    ext ⟨i, j⟩
    rw [Finset.mem_union, mem_inversionSet, mem_inversionSet, mem_inversionSet]
    by_cases hij : i < j
    · simp only [hij, true_and, FinitaryPerm.mul_apply]
      by_cases hJ : j.val ≤ m
      · have hI : i.val ≤ m := (show i.val < j.val from hij).le.trans hJ
        have hi : V i = i := shiftBlockPerm_below m v hI
        have hj : V j = j := shiftBlockPerm_below m v hJ
        simp only [hi, hj, not_lt_of_ge hij.le, or_false]
      · have hj : m < (V j).val := shiftBlockPerm_above m v (lt_of_not_ge hJ)
        rw [hu _ hj, hu _ (lt_of_not_ge hJ)]
        by_cases hI : i.val ≤ m
        · have hi : V i = i := shiftBlockPerm_below m v hI
          have hU : (u i).val ≤ m := (hu.apply_le_iff i).mpr hI
          have h₁ : ¬ V j < u i := not_lt_of_ge (hU.trans hj.le)
          have h₂ : ¬ j < u i := not_lt_of_ge (hU.trans (lt_of_not_ge hJ).le)
          have h₃ : ¬ V j < i := not_lt_of_ge (hI.trans hj.le)
          simp [hi, h₁, h₂, h₃]
        · have hi : m < (V i).val := shiftBlockPerm_above m v (lt_of_not_ge hI)
          rw [hu _ hi, hu _ (lt_of_not_ge hI)]
          simp [not_lt_of_ge hij.le]
    · simp [hij]
  calc
    (u * V).length = (u.inversionSet ∪ V.inversionSet).card := congrArg Finset.card hUnion
    _ = u.length + V.length := Finset.card_union_of_disjoint hDisj
    _ = u.length + v.length := by rw [show V.length = v.length from shiftBlockPerm_length m v]

end Counting
