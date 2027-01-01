module

public import SchubertCounting.Paper.CountingPrimeChartVarEq
public import SchubertCounting.Paper.CountingPrimeReaderFP

/-!
# The matched anchors, computed

The anchors of a label are matched with the allowed positions in order (`anchorRows`). On the
input of a triple and a label, the anchor matched with the allowed position of rank `ℓ` has the
index of the fixed index of rank `ℓ` of the anchor list (`Counting.PrimeChart.ancPos`,
`Counting.PrimeChart.ancPos_of`), found by search.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming Finset VecVer BruhatIntervals.TypeA

/-- The anchor index of the position of index `e`, read from the input. -/
noncomputable def ancOf (y : List Bool) (e : ℕ) : ℕ := rdAnc (pair y y) e

/-- The number of fixed indices of the anchor list below `e`. -/
noncomputable def ancCnt (y : List Bool) (e : ℕ) : ℕ :=
  ((range e).filter fun k => ancOf y k = k).card

/-- The index of the anchor of rank `ℓ`, by search. -/
noncomputable def ancPos (y : List Bool) (ℓ : ℕ) : ℕ :=
  firstIdx (fun e => ancOf y e = e ∧ ancCnt y e = ℓ) (numLower (nOf y))

/-! ### Polynomial time -/

variable {X : List Bool → List Bool} {I : List Bool → ℕ}

/-- The anchor indices read from the input form a polynomial-time family. -/
theorem ancOf_ufam : UFam ancOf :=
  UFam.of fun hX hI => rdAnc_unary (mem_FP_pair hX hX) hI

/-- The counts of fixed anchor indices form a polynomial-time family. -/
theorem ancCnt_ufam : UFam ancCnt :=
  UFam.of @fun X _ hX hI => unary_count' (P := fun z k => ancOf (X z) k = k) hI
    (FPPred.eq (ancOf_ufam.at (fst_comp hX) UnaryFn.index) UnaryFn.index)

/-- The indices of the anchors by rank form a polynomial-time family. -/
theorem ancPos_ufam : UFam ancPos :=
  UFam.of @fun X I hX hI => UnaryFn.firstIdx_of_iff
    (p := fun z e => ancOf (X z) e = e ∧ ancCnt (X z) e = I z) (numLower_unary (nOf_unary hX))
    ((FPPred.eq (ancOf_ufam.at (fst_comp hX) UnaryFn.index) UnaryFn.index).and (FPPred.eq
      (ancCnt_ufam.at (fst_comp hX) UnaryFn.index) (hI.comp pairFst_mem_FP)))
    fun z j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-! ### On the input of a triple and a label -/

variable {n : ℕ} {u v w : Equiv.Perm (Fin n)} (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ) (p : ℕ)
  (hn : 2 ≤ n)
  (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w) (hw : (permutationCoxeterSystem n).BruhatLE v w)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w))
include hn hbal hu hw hL

/-- **The matched anchor of an allowed position.** -/
theorem ancPos_of (f : AllowedPos (Fin.revPerm * w)) :
    ancPos (primeIn u v w j E p) (allowedRank f) =
      posIdx n (anchorRows (Fin.revPerm * w) (Label.ofData j E) f) := by
  obtain ⟨-, -, hanc⟩ := rd_primeIn (p := p) (j := j) (E := E) hn hbal hu hw
    (primeIn u v w j E p)
  have hN : nOf (primeIn u v w j E p) = n :=
    nOf_of u v w (tripOf_primeIn u v w) (by omega)
  unfold ancPos ancCnt ancOf
  rw [hN, firstIdx_congr (q := fun e => anchorIdx j e = e ∧
    ((range e).filter fun k => anchorIdx j k = k).card = allowedRank f) fun e he => by
      rw [hanc e he, filter_congr fun k hk => by
        rw [hanc k ((mem_range.1 hk).trans he)]]]
  set ψ := Fintype.orderIsoFinOfCardEq (AllowedPos (Fin.revPerm * w)) rfl
  set φ := Fintype.orderIsoFinOfCardEq (Label.ofData j E).Anchor hL.card_anchor
  set b : (Label.ofData j E).Anchor := φ (ψ.symm f)
  have hrows : anchorRows (Fin.revPerm * w) (Label.ofData j E) f = b.1 := by
    simp only [anchorRows, hL.card_anchor, ↓reduceDIte]; rfl
  have hrank : allowedRank f =
      ((range (posIdx n b.1)).filter fun k => anchorIdx j k = k).card := by
    have h1 : (ψ.symm f : ℕ) = (φ.symm b : ℕ) := by simp [b]
    unfold allowedRank
    rw [h1, val_orderIso_fin φ.symm b]
    exact card_anchor_lt (Label.ofData j E) b
  have hfix : anchorIdx j (posIdx n b.1) = posIdx n b.1 := by
    rw [anchorIdx_posIdx]
    exact congrArg (fun e => ((posIdx n) e : ℕ)) b.2
  rw [hrows, hrank]
  exact firstIdx_rank (fun e => anchorIdx j e = e) hfix (posIdx n b.1).isLt

end Counting.PrimeChart
