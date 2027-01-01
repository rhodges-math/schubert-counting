module

public import SchubertCounting.Paper.CountingConsistencyTest
public import SchubertCounting.Paper.CountingPrimeTestDefs

/-!
# The index data of the reading at `θ = 0`, from the codes

The reading at `θ = 0` needs, for the code of a triple `(u, v; w)` of rank `n ≥ 2` and of a
label `(j, 𝓔)`, the number `N` of positions, the number `m` of classes and, for the position of
index `i`, the column of `M` of its anchor. All three are read from the anchor list of the label:
* `ancRead_tripleCode`, `numPos_tripleCode`: the anchor list read by the checks of the label code is
  the anchor list of `j`, and `N = n(n+1)/2`;
* `card_allowedPos_fixed`: `m` is the number of fixed indices of the anchor list;
* `allowedRank_labelCol`: the column of the anchor of `e` is the number of fixed indices below
  the anchor index of `e` (anchors and columns are matched in order).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich BruhatIntervals.TypeA LinearProgramming

variable {n : ℕ}

private theorem ancRead_of_eq {x : List Bool} (hv : ValidPermutationTriple (icode x)) {m : ℕ}
    (hm : rk x = m) (u v w : Equiv.Perm (Fin m))
    (hperm : ∀ k i, (perm x hv k i).val = (![u, v, w] k (Fin.cast hm i)).val) (h1 : m ≠ 1)
    (hbal : (permutationCoxeterSystem m).length w =
      (permutationCoxeterSystem m).length u + (permutationCoxeterSystem m).length v)
    (hu : (permutationCoxeterSystem m).BruhatLE u w)
    (hw : (permutationCoxeterSystem m).BruhatLE v w) (j : LowerPos m → LowerPos m)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
    {e : ℕ} (he : e < numLower m) :
    ancRead x (checkWord x (labelCode j E)) e = anchorIdx j e := by
  subst hm
  have e0 : perm x hv 0 = u := Equiv.ext fun i => Fin.ext (by simpa using hperm 0 i)
  have e1 : perm x hv 1 = v := Equiv.ext fun i => Fin.ext (by simpa using hperm 1 i)
  have e2 : perm x hv 2 = w := Equiv.ext fun i => Fin.ext (by simpa using hperm 2 i)
  subst e0 e1 e2
  have hb : invCount x 2 = invCount x 0 + invCount x 1 := by
    have h0 : invCount x 0 = _ := invCount_eq_length hv 0
    have h1 : invCount x 1 = _ := invCount_eq_length hv 1
    have h2 : invCount x 2 = _ := invCount_eq_length hv 2
    omega
  have hx : TripleOK x := ⟨hv, h1, hb, (bruhatTest_iff hv 0).2 hu, (bruhatTest_iff hv 1).2 hw⟩
  exact ancRead_check hx E (by rwa [numPos_eq])

/-- **The anchor list read back** from the codes of a triple of rank `n ≥ 2` and of a label. -/
theorem ancRead_tripleCode (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hw : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
    {e : ℕ} (he : e < numLower n) :
    ancRead (tripleCode u v w) (checkWord (tripleCode u v w) (labelCode j E)) e =
      anchorIdx j e :=
  ancRead_of_eq (valid_tripleCode u v w (by omega)) (rk_tripleCode u v w (by omega)) u v w
    (perm_tripleCode u v w (by omega)) (by omega) hbal hu hw j E he

/-- The number of positions read from the code of a triple is `N`. -/
theorem numPos_tripleCode (u v w : Equiv.Perm (Fin n)) (hn : 0 < n) :
    numPos (tripleCode u v w) = numLower n := by
  rw [numPos_eq, rk_tripleCode u v w hn]

/-- The anchor index of a position is the index of its anchor. -/
theorem anchorIdx_posIdx (j : LowerPos n → LowerPos n) (e : LowerPos n) :
    anchorIdx j (posIdx n e) = posIdx n (j e) := by
  rw [anchorIdx, dite_eq_left (posIdx n e).isLt]
  simp

/-- The value of an order isomorphism onto `Fin m` is the number of elements below. -/
theorem val_orderIso_fin {β : Type*} [LinearOrder β] [Fintype β] {m : ℕ} (ψ : β ≃o Fin m)
    (b : β) : ((ψ b : Fin m) : ℕ) = (Finset.univ.filter fun c => c < b).card := by
  rw [← Fin.card_Iio (ψ b)]
  symm
  refine Finset.card_bij (fun c _ => ψ c) (fun c hc => ?_) (fun c₁ _ c₂ _ h => ψ.injective h)
    (fun i hi => ⟨ψ.symm i, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simpa using hc
  · simp only [Finset.mem_Iio] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ψ.lt_iff_lt, ψ.apply_symm_apply]
    exact hi

variable {d : ℕ}

/-- The anchors below an anchor `b` are the fixed indices of the anchor list below that of `b`. -/
theorem card_anchor_lt (L : Label n d) (b : L.Anchor) :
    (Finset.univ.filter fun c : L.Anchor => c < b).card =
      ((Finset.range (posIdx n b.1)).filter fun k => anchorIdx L.anchor k = k).card := by
  refine Finset.card_bij (fun c _ => (posIdx n c.1 : ℕ)) (fun c hc => ?_)
    (fun c₁ _ c₂ _ h => Subtype.ext ((posIdx n).injective (Fin.ext h))) (fun k hk => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Fin.lt_def.1 ((posIdx n).lt_iff_lt.2 hc), ?_⟩
    rw [anchorIdx_posIdx, c.2]
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hkN : k < numLower n := hk.1.trans (posIdx n b.1).isLt
    have hfix : L.anchor ((posIdx n).symm ⟨k, hkN⟩) = (posIdx n).symm ⟨k, hkN⟩ := by
      have h2 := hk.2
      rw [anchorIdx, dite_eq_left hkN] at h2
      apply (posIdx n).injective
      apply Fin.ext
      simpa using h2
    refine ⟨⟨_, hfix⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    change (posIdx n).symm ⟨k, hkN⟩ < b.1
    rw [← (posIdx n).lt_iff_lt, OrderIso.apply_symm_apply, Fin.lt_def]
    exact hk.1

variable {z : Equiv.Perm (Fin n)} {L : Label n d}

/-- **The number `m` of classes** is the number of fixed indices of the anchor list. -/
theorem card_allowedPos_fixed (hL : L.IsLabel z) :
    Fintype.card (AllowedPos z) =
      ((Finset.range (numLower n)).filter fun k => anchorIdx L.anchor k = k).card := by
  rw [← hL.card_anchor, ← card_fixed_jOf (fun e he => anchorIdx_lt _ he)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by rw [jOf_anchorIdx])

variable {a a' : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- **The column of the anchor of `e`**: the number of fixed indices of the anchor list below the
anchor index of `e`. -/
theorem allowedRank_labelCol (hL : L.IsLabel z) (e : LowerPos n) :
    allowedRank (labelCol hL e) =
      ((Finset.range (anchorIdx L.anchor (posIdx n e))).filter
        fun k => anchorIdx L.anchor k = k).card := by
  have h := anchorRows_labelCol hL e
  simp only [anchorRows, hL.card_anchor, ↓reduceDIte] at h
  set φ := Fintype.orderIsoFinOfCardEq L.Anchor hL.card_anchor
  have hb : L.anchor (L.anchor e) = L.anchor e := hL.anchor_anchor e
  have h2 : (Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm (labelCol hL e) =
      φ.symm (⟨L.anchor e, hb⟩ : L.Anchor) := by
    rw [← φ.symm_apply_apply ((Fintype.orderIsoFinOfCardEq (AllowedPos z) rfl).symm
      (labelCol hL e))]
    congr 1
    exact Subtype.ext h
  unfold allowedRank
  rw [h2]
  exact (val_orderIso_fin φ.symm _).trans ((card_anchor_lt L _).trans (by rw [anchorIdx_posIdx]))

end Counting
