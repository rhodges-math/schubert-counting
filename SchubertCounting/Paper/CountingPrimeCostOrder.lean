module

public import SchubertCounting.Paper.CountingPrimeChartAnc

/-! # The positions and coordinates of the label costs

The nonanchor positions are read in position order. The weight coordinates have their own order:
strictly lower positions by column and decreasing row, followed by the diagonal. The weight of a
position has digit one at the coordinates in the corresponding column through that row.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming Finset VecVer

/-- The number of nonanchor positions below `e`. -/
noncomputable def nonAnchorCount (y : List Bool) (e : ℕ) : ℕ :=
  ((range e).filter fun t => ancOf y t ≠ t).card

private theorem nonAnchorCount_ufam : UFam nonAnchorCount :=
  UFam.of @fun Y _ hY hE => unary_count' (P := fun q t => ancOf (Y q) t ≠ t) hE
    ((FPPred.eq (ancOf_ufam.at (fst_comp hY) UnaryFn.index) UnaryFn.index).not)

/-- The position index of the nonanchor of number `k`. -/
noncomputable def nonAnchorPos (y : List Bool) (k : ℕ) : ℕ :=
  firstIdx (fun e => ancOf y e ≠ e ∧ nonAnchorCount y e = k) (numLower (nOf y))

/-- Searching for a nonanchor by its rank is polynomial-time. -/
theorem nonAnchorPos_ufam : UFam nonAnchorPos :=
  UFam.of @fun Y K hY hK => UnaryFn.firstIdx_of_iff
    (p := fun q e => ancOf (Y q) e ≠ e ∧ nonAnchorCount (Y q) e = K q)
    (numLower_unary (nOf_unary hY))
    (((FPPred.eq (ancOf_ufam.at (fst_comp hY) UnaryFn.index) UnaryFn.index).not).and
      (FPPred.eq (nonAnchorCount_ufam.at (fst_comp hY) UnaryFn.index) (hK.comp pairFst_mem_FP)))
    fun q k _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem card_nonAnchor_lt {n d : ℕ} (L : Label n d) (b : L.NonAnchor) :
    (univ.filter fun c : L.NonAnchor => c < b).card =
      ((range (posIdx n b.1)).filter fun k => anchorIdx L.anchor k ≠ k).card := by
  refine card_bij (fun c _ => (posIdx n c.1 : ℕ)) (fun c hc => ?_)
    (fun _ _ _ _ h => Subtype.ext ((posIdx n).injective (Fin.ext h))) (fun k hk => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_filter, mem_range, anchorIdx_posIdx]
    exact ⟨Fin.lt_def.1 ((posIdx n).lt_iff_lt.2 hc),
      fun he => c.2 ((posIdx n).injective (Fin.ext he))⟩
  · simp only [mem_filter, mem_range] at hk
    have hkN : k < numLower n := hk.1.trans (posIdx n b.1).isLt
    let e := (posIdx n).symm ⟨k, hkN⟩
    have he : posIdx n e = ⟨k, hkN⟩ := (posIdx n).apply_symm_apply _
    have hf : L.anchor e ≠ e := fun hc => hk.2 (by
      rw [← show (posIdx n e : ℕ) = k from congrArg Fin.val he, anchorIdx_posIdx, hc])
    refine ⟨⟨e, hf⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, congrArg Fin.val he⟩
    change e < b.1
    rw [← (posIdx n).lt_iff_lt, he, Fin.lt_def]
    exact hk.1

/-- On the label input, the search gives the index of the chosen nonanchor. -/
theorem nonAnchorPos_of {n d : ℕ} {L : Label n d} {y : List Bool} (hN : nOf y = n)
    (hA : ∀ e < numLower n, ancOf y e = anchorIdx L.anchor e)
    (hsize : Fintype.card L.NonAnchor = d) (k : Fin d) :
    nonAnchorPos y k = posIdx n (L.nonAnchorAt hsize k) := by
  unfold nonAnchorPos nonAnchorCount
  rw [hN, firstIdx_congr (q := fun e => anchorIdx L.anchor e ≠ e ∧
    ((range e).filter fun t => anchorIdx L.anchor t ≠ t).card = k.val) fun e he => by
      rw [hA e he, filter_congr fun t ht => by rw [hA t ((mem_range.mp ht).trans he)]]]
  let b := Fintype.orderIsoFinOfCardEq L.NonAnchor hsize k
  have hIdx : L.nonAnchorAt hsize k = b.1 := rfl
  have hr : k.val = ((range (posIdx n b.1)).filter fun t => anchorIdx L.anchor t ≠ t).card := by
    rw [← card_nonAnchor_lt L b, ← val_orderIso_fin
      (Fintype.orderIsoFinOfCardEq L.NonAnchor hsize).symm b]
    simp only [b, OrderIso.symm_apply_apply]
  have hb : anchorIdx L.anchor (posIdx n b.1) ≠ (posIdx n b.1).val := by
    rw [anchorIdx_posIdx]
    exact fun he => b.2 ((posIdx n).injective (Fin.ext he))
  rw [hIdx, hr]
  exact firstIdx_rank _ hb (posIdx n b.1).isLt

/-- The valid number below `n * n` with exactly `k` valid numbers of smaller key. -/
def coordPos (n k : ℕ) : ℕ :=
  firstIdx (fun t => PV n t ∧ crk n t = k) (n * n)

private theorem coordPos_unary {N K : List Bool → ℕ} (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn fun q => coordPos (N q) (K q) :=
  UnaryFn.firstIdx_of_iff (p := fun q t => PV (N q) t ∧ crk (N q) t = K q) (hN.mul hN)
    ((pv_fpPred hN.lift UnaryFn.index).and
      (FPPred.eq (crk_unary hN.lift UnaryFn.index) hK.lift))
    fun q t _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem coordPos_eq {n : ℕ} (t : Fin (numLower n)) :
    coordPos n t = pidx (coordIso n t) := by
  let e : LowerPos n := coordIso n t
  have ht : (coordIso n).symm (WeightCoord.ofPos e) = t := (coordIso n).symm_apply_apply t
  have hr : crk n (pidx e) = t.val := (coordIso_symm_val e).symm.trans (congrArg Fin.val ht)
  have ha : coordPos n t < n * n := firstIdx_lt_iff.2 ⟨pidx e, pidx_lt e, pv_pidx e, hr⟩
  unfold coordPos at ha ⊢
  obtain ⟨hu, hv⟩ := firstIdx_spec ha
  have hx : (coordIso n).symm (WeightCoord.ofPos (posOf _ ha hu)) = t := Fin.ext (by
    rw [coordIso_symm_val, pidx_posOf]
    exact hv)
  have he : posOf _ ha hu = e := (coordIso n).symm.injective (hx.trans ht.symm)
  have hh := congrArg pidx he
  rw [pidx_posOf] at hh
  exact hh

/-- The zero or one digit of the weight of position `e` at coordinate `t`. -/
noncomputable def stdDigit (y : List Bool) (e t : ℕ) : ℕ :=
  if coordPos (nOf y) t % nOf y = posCol y e ∧ coordPos (nOf y) t / nOf y ≤ posRow y e then 1
  else 0

/-- The standard weight digits are polynomial-time. -/
theorem stdDigit_unary {Y : List Bool → List Bool} {E T : List Bool → ℕ}
    (hY : Y ∈ FP) (he : UnaryFn E) (ht : UnaryFn T) :
    UnaryFn fun q => stdDigit (Y q) (E q) (T q) := by
  have hN := nOf_unary hY
  have hc := coordPos_unary hN ht
  exact UnaryFn.ite ((FPPred.eq (hc.mod hN) (posCol_ufam.at hY he)).and
    (FPPred.le (hc.div hN) (posRow_ufam.at hY he))) (UnaryFn.const 1) (UnaryFn.const 0)

/-- The read digit is the indicator of the corresponding weight coordinate. -/
theorem stdDigit_of {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
    (hy : tripOf y = tripleCode u v w) (hn : 0 < n) (e : LowerPos n) (t : Fin (numLower n)) :
    (stdDigit y (posIdx n e) t : ℚ) = stdWeight e t := by
  rw [stdDigit, posCol_of u v w hy hn, posRow_of u v w hy hn, nOf_of u v w hy hn, coordPos_eq]
  let q : LowerPos n := coordIso n t
  change (Nat.cast : ℕ → ℚ) (if pidx q % n = e.col.val ∧ pidx q / n ≤ e.row.val then 1 else 0) =
    colInd q.col.val q.row.val e.col.val e.row.val
  rw [pidx_div q, pidx_mod q, colInd]
  split_ifs <;> norm_num

end Counting.PrimeChart
