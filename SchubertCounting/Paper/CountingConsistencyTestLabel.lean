module

public import SchubertCounting.Paper.CountingConsistencyTestCheck

/-!
# The label checks decide Definition 2.38

* `labelChecks_iff`: **the checks `AnchorsOK`, the magnitude bound and `IndexOK` hold exactly
  when `ofData j 𝓔` is a label** (Definition 2.38);
* `matOf_check`: under the magnitude bound the matrix read is `𝓔`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings LinearProgramming

/-- The rows of `ofData j 𝓔` vanish at the anchors. -/
theorem ofData_row_anchor {n d : ℕ} {j : LowerPos n → LowerPos n} (E : Matrix (Fin d) (Fin d) ℤ)
    {e : LowerPos n} (he : j e = e) : (Label.ofData j E).row e = 0 :=
  dite_eq_right fun h => h.2 he

variable {x : List Bool} (hx : TripleOK x) {j : LowerPos (rk x) → LowerPos (rk x)}
  (E : Matrix (Fin (dimP x hx.valid)) (Fin (dimP x hx.valid)) ℤ)

/-- The entry `𝓔_{ki}` sits at the row-major index `k d + i`. -/
theorem rowMajor_index (k i : Fin (dimP x hx.valid)) :
    rowMajor E (k.val * dimP x hx.valid + i.val) = E k i ∧
      k.val * dimP x hx.valid + i.val < dimW x * dimW x := by
  refine ⟨congrFun (congrFun (matOf_rowMajor E) k) i, ?_⟩
  rw [← hx.dimP_eq]
  have := k.2; have := i.2
  nlinarith

/-- Under the magnitude bound the matrix read is `𝓔`. -/
theorem matOf_check (hE : ∀ t < dimW x * dimW x, (rowMajor E t).natAbs ≤ numCls x) :
    matOf (dimP x hx.valid) (entRead x (checkWord x (labelCode j E))) = E := by
  refine (matOf_congr fun t ht => ?_).trans (matOf_rowMajor E)
  rw [hx.dimP_eq] at ht
  exact entRead_check hx E hE ht

variable (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
include hj1 hj2

/-- **The label checks hold exactly for the labels** (Definition 2.38). -/
theorem labelChecks_iff :
    LabelChecks x (labelCode j E) ↔
      (Label.ofData j E).IsLabel (Fin.revPerm * perm x hx.valid 2) := by
  have hm : Fintype.card (AllowedPos (Fin.revPerm * perm x hx.valid 2)) = numCls x :=
    hx.card_allowedPos
  have hm1 : 1 ≤ numCls x := by
    rw [← hm, Counting.card_allowedPos]; have := rk_pos hx.valid; omega
  have hnum : numCls x + dimP x hx.valid = numLower (rk x) := by
    rw [hx.dimP_eq, ← numPos_eq]; unfold numCls at hm1 ⊢; omega
  have hcardN : Fintype.card {e : LowerPos (rk x) // j e = e} = numCls x →
      Fintype.card (Label.ofAnchor (d := dimP x hx.valid) j).NonAnchor = dimP x hx.valid := by
    intro hc
    have := Fintype.card_subtype_compl (fun e : LowerPos (rk x) => j e = e)
    change Fintype.card {e : LowerPos (rk x) // ¬ j e = e} = _
    rw [this, hc]
    have : Fintype.card (LowerPos (rk x)) = numLower (rk x) := rfl
    omega
  have hmag : ∀ t < dimW x * dimW x, (magRead x (checkWord x (labelCode j E)) t ≤ numCls x ↔
      (rowMajor E t).natAbs ≤ numCls x) := fun t ht => by
    rw [magRead_check hx E ht]; omega
  constructor
  · rintro ⟨ha, hb, hi⟩
    have hc := (anchorsOK_check_iff hx E hj1 hj2).1 ha
    have hE : ∀ t < dimW x * dimW x, (rowMajor E t).natAbs ≤ numCls x :=
      fun t ht => (hmag t ht).1 (hb t ht)
    have hN := hcardN (by rw [hc, hm])
    have hc' : Fintype.card (Label.ofData j E).Anchor =
        Fintype.card (AllowedPos (Fin.revPerm * perm x hx.valid 2)) := hc
    have hN' : Fintype.card (Label.ofData j E).NonAnchor = dimP x hx.valid :=
      (card_nonAnchor_eq (Label.ofData j E)).trans hN
    have hrow0 : ∀ e, j e = e → (Label.ofData j E).row e = 0 := fun e he =>
      ofData_row_anchor E he
    refine ⟨hj1, hj2, hc', hN', hrow0, fun e i => ?_, ?_⟩
    · by_cases he : j e = e
      · rw [hrow0 e he, Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _
      · rw [ofData_row E hN he, hm]
        obtain ⟨h1, h2⟩ := rowMajor_index hx E ((Fintype.orderIsoFinOfCardEq _ hN).symm ⟨e, he⟩) i
        rw [← h1, Int.abs_eq_natAbs]
        exact_mod_cast hE _ h2
    · have h1 := ((indexOK_iff hx.dimP_eq).1 hi).1
      have h2 : (Label.ofData j E).exponentMatrix = E := exponentMatrix_ofData j E hN
      rw [matOf_check hx E hE] at h1
      rw [h2]
      exact h1
  · intro hL
    have hN : Fintype.card (Label.ofAnchor (d := dimP x hx.valid) j).NonAnchor =
        dimP x hx.valid := (card_nonAnchor_eq (Label.ofData j E)).symm.trans hL.card_nonAnchor
    have hEx := exponentMatrix_ofData j E hN
    have hE : ∀ t < dimW x * dimW x, (rowMajor E t).natAbs ≤ numCls x := fun t _ => by
      rw [← hm, ← hEx]
      exact natAbs_rowMajor_le (fun k i => abs_exponentMatrix_le hL k i) t
    refine ⟨(anchorsOK_check_iff hx E hj1 hj2).2 hL.card_anchor,
      fun t ht => (hmag t ht).2 (hE t ht), (indexOK_iff hx.dimP_eq).2 ⟨?_, ?_⟩⟩
    · rw [matOf_check hx E hE, ← hEx]; exact hL.det_ne
    · rw [hRead_check hx E, matOf_check hx E hE, ← hEx]
      exact Int.natAbs_pos.2 hL.det_ne

end Counting
