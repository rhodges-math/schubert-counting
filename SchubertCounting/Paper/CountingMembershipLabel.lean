module

public import SchubertCounting.Paper.CountingMembershipCode

/-!
# Partitions as anchor lists, and labels as data (§6.4)

"Encode the partition by listing `j(e)` in position order. Check that `j(e) ≤ e`, that
`j(j(e)) = j(e)` and that the list has exactly `m` distinct anchors." An anchor list `anc` with
values below `N` is the anchor map `jOf anc` on positions, and the checks are the conditions of
Definition 2.34 on it (`jOf_le_iff`, `jOf_jOf_iff`, `card_fixed_jOf`). A label satisfying
Definition 2.34 is determined by its anchor map and its exponent matrix (`ofData_eq`).
-/

@[expose] public section

namespace Counting

variable {n d : ℕ}

/-- Counting a prefix of `Fin n` by values. -/
theorem card_filter_fin {p : ℕ} (hp : p ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin n => i.val < p ∧ P i.val).card =
      ((Finset.range p).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨⟨j, by omega⟩, hj, rfl⟩

/-- The map on positions of an anchor list (values taken modulo `N`). -/
noncomputable def jOf (anc : ℕ → ℕ) (p : LowerPos n) : LowerPos n :=
  (posIdx n).symm ⟨anc (posIdx n p) % numLower n, Nat.mod_lt _ (posIdx n p).pos⟩

/-- The index of `jOf anc p`. -/
theorem posIdx_jOf (anc : ℕ → ℕ) (p : LowerPos n) :
    (posIdx n (jOf anc p)).val = anc (posIdx n p) % numLower n := by
  simp [jOf]

/-- Anchor indices are positions. -/
theorem anchorIdx_lt (j : LowerPos n → LowerPos n) {e : ℕ} (he : e < numLower n) :
    anchorIdx j e < numLower n := by
  simp [anchorIdx, he]

/-- The anchor list of `jOf anc` is `anc`. -/
theorem anchorIdx_jOf {anc : ℕ → ℕ} (hanc : ∀ e < numLower n, anc e < numLower n) {e : ℕ}
    (he : e < numLower n) : anchorIdx (jOf (n := n) anc) e = anc e := by
  rw [anchorIdx, dite_eq_left he, posIdx_jOf, OrderIso.apply_symm_apply]
  exact Nat.mod_eq_of_lt (hanc e he)

/-- The anchor map of the anchor list of `j` is `j`. -/
theorem jOf_anchorIdx (j : LowerPos n → LowerPos n) : jOf (anchorIdx j) = j := by
  funext p
  apply (posIdx n).injective
  apply Fin.ext
  rw [posIdx_jOf, anchorIdx, dite_eq_left (posIdx n p).isLt, Nat.mod_eq_of_lt (Fin.isLt _)]
  simp

/-- The anchor map depends only on the anchor list below `N`. -/
theorem jOf_congr {anc anc' : ℕ → ℕ} (h : ∀ e < numLower n, anc e = anc' e) :
    jOf (n := n) anc = jOf anc' := by
  funext p
  simp only [jOf, h _ (posIdx n p).isLt]

/-- Statements on all positions are statements on all indices below `N`. -/
theorem forall_posIdx_iff (Q : ℕ → Prop) :
    (∀ p : LowerPos n, Q (posIdx n p).val) ↔ ∀ e < numLower n, Q e := by
  constructor
  · intro h e he
    simpa using h ((posIdx n).symm ⟨e, he⟩)
  · exact fun h p => h _ (posIdx n p).isLt

variable {anc : ℕ → ℕ} (hanc : ∀ e < numLower n, anc e < numLower n)
include hanc

/-- The index of `jOf anc p`, for an anchor list below `N`. -/
theorem posIdx_jOf' (p : LowerPos n) : (posIdx n (jOf anc p)).val = anc (posIdx n p) := by
  rw [posIdx_jOf, Nat.mod_eq_of_lt (hanc _ (posIdx n p).isLt)]

/-- `j(e) ≤ e` for all positions is the check `anc e ≤ e`. -/
theorem jOf_le_iff : (∀ p : LowerPos n, jOf anc p ≤ p) ↔ ∀ e < numLower n, anc e ≤ e := by
  rw [← forall_posIdx_iff]
  refine forall_congr' fun p => ?_
  rw [← (posIdx n).le_iff_le, Fin.le_iff_val_le_val, posIdx_jOf' hanc]

/-- `j(j(e)) = j(e)` for all positions is the check `anc (anc e) = anc e`. -/
theorem jOf_jOf_iff :
    (∀ p : LowerPos n, jOf anc (jOf anc p) = jOf anc p) ↔
      ∀ e < numLower n, anc (anc e) = anc e := by
  rw [← forall_posIdx_iff]
  refine forall_congr' fun p => ?_
  rw [← (posIdx n).injective.eq_iff, Fin.ext_iff, posIdx_jOf' hanc, posIdx_jOf' hanc]

/-- The number of anchors of `jOf anc` is the number of fixed indices of `anc`. -/
theorem card_fixed_jOf :
    Fintype.card {p : LowerPos n // jOf anc p = p} =
      ((Finset.range (numLower n)).filter fun e => anc e = e).card := by
  rw [← card_filter_fin le_rfl, ← Fintype.card_subtype]
  refine Fintype.card_congr ((posIdx n).toEquiv.subtypeEquiv fun p => ?_)
  simp only [RelIso.coe_fn_toEquiv, Fin.is_lt, true_and]
  rw [← (posIdx n).injective.eq_iff, Fin.ext_iff, posIdx_jOf' hanc]

omit hanc

/-- The matrix with row-major entries `entv`. -/
def matOf (d : ℕ) (entv : ℕ → ℤ) : Matrix (Fin d) (Fin d) ℤ := fun k i => entv (k.val * d + i.val)

/-- Row-major entries of `matOf`. -/
theorem rowMajor_matOf (entv : ℕ → ℤ) {t : ℕ} (ht : t < d * d) :
    rowMajor (matOf d entv) t = entv t := by
  rw [rowMajor, dite_eq_left ht, matOf]
  simp only [Nat.div_add_mod']

/-- `matOf` inverts `rowMajor`. -/
theorem matOf_rowMajor (E : Matrix (Fin d) (Fin d) ℤ) : matOf d (rowMajor E) = E := by
  ext k i
  have h1 : k.val * d + i.val < d * d := by nlinarith [k.isLt, i.isLt]
  have h2 : (k.val * d + i.val) / d = k.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Fin.pos i), Nat.div_eq_of_lt i.isLt, zero_add]
  have h3 : (k.val * d + i.val) % d = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp only [matOf, rowMajor, dite_eq_left h1, h2, h3]

/-- `matOf` depends only on the entries below `d²`. -/
theorem matOf_congr {entv entv' : ℕ → ℤ} (h : ∀ t < d * d, entv t = entv' t) :
    matOf d entv = matOf d entv' := by
  ext k i
  exact h _ (by nlinarith [k.isLt, i.isLt])

/-- The rows of `ofData j 𝓔` at nonanchor positions are the rows of `𝓔`. -/
theorem ofData_row {j : LowerPos n → LowerPos n} (E : Matrix (Fin d) (Fin d) ℤ)
    (h : Fintype.card (Label.ofAnchor (d := d) j).NonAnchor = d) {e : LowerPos n}
    (he : j e ≠ e) :
    (Label.ofData j E).row e = E ((Fintype.orderIsoFinOfCardEq _ h).symm ⟨e, he⟩) := by
  have hc : Fintype.card (Label.ofAnchor (d := d) j).NonAnchor = d ∧ j e ≠ e := ⟨h, he⟩
  exact dite_eq_left hc

/-- **The exponent matrix of `ofData j 𝓔` is `𝓔`** when there are `d` nonanchor positions. -/
theorem exponentMatrix_ofData (j : LowerPos n → LowerPos n) (E : Matrix (Fin d) (Fin d) ℤ)
    (h : Fintype.card (Label.ofAnchor (d := d) j).NonAnchor = d) :
    (Label.ofData j E).exponentMatrix = E := by
  have h' : Fintype.card (Label.ofData j E).NonAnchor = d := h
  ext k i
  have e1 : (Label.ofData j E).exponentMatrix k i =
      (Label.ofData j E).row ((Label.ofData j E).nonAnchorAt h' k) i := by
    unfold Label.exponentMatrix
    exact congrFun (congrFun (dite_eq_left h') k) i
  have e2 : (Fintype.orderIsoFinOfCardEq _ h).symm
      ⟨(Label.ofData j E).nonAnchorAt h' k, (Label.ofData j E).anchor_nonAnchorAt_ne h' k⟩ = k :=
    (Fintype.orderIsoFinOfCardEq _ h).symm_apply_apply k
  rw [e1, ofData_row E h ((Label.ofData j E).anchor_nonAnchorAt_ne h' k), e2]

/-- **A label is determined by its anchor map and its exponent matrix** (Definition 2.34). -/
theorem ofData_eq {z : Equiv.Perm (Fin n)} {L : Label n d} (hL : L.IsLabel z) :
    Label.ofData L.anchor L.exponentMatrix = L := by
  obtain ⟨anchor, row⟩ := L
  have hc : Fintype.card (Label.ofAnchor (d := d) anchor).NonAnchor = d := hL.card_nonAnchor
  simp only [Label.ofData, Label.mk.injEq, true_and]
  funext e i
  by_cases he : anchor e = e
  · rw [dite_eq_right (fun h => h.2 he)]
    exact (congrFun (hL.row_anchor e he) i).symm
  · rw [dite_eq_left ⟨hc, he⟩, Label.exponentMatrix_apply hL]
    exact congrFun (congrArg row (congrArg Subtype.val
      ((Fintype.orderIsoFinOfCardEq _ hc).apply_symm_apply ⟨e, he⟩))) i

end Counting
