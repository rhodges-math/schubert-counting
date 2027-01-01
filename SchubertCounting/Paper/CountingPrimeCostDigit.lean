module

public import SchubertCounting.Paper.CountingPrimeCostLabel
public import SchubertCounting.Paper.CountingPrimeCostOrder

/-! # The integer digits of the parameter weights

Each digit is a row of the scaled inverse applied to the corresponding anchor differences.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming Finset BruhatIntervals.TypeA

private theorem widenWord {W V : List Bool → ℕ} {F : List Bool → ℤ}
    (hV : UnaryFn V) (hF : WordFn W F) (hFit : ∀ y, Fits (W y) (F y))
    (hWidth : ∀ y, W y ≤ V y) : WordFn V F :=
  (Ellipsoid.WordFn.wordInt hV hF (fun y => by rw [length_word]; exact hWidth y)).of_eq
    fun y => wordInt_word (hFit y)

/-- The determinant magnitude can be written at a wider polynomial-time width. -/
theorem weightRead_wordFn_wide {W : List Bool → ℕ} (hW : UnaryFn W)
    (hWidth : ∀ y, scaledInvWidth y ≤ W y) : WordFn W weightRead :=
  widenWord hW weightRead_wordFn weightRead_fits hWidth

/-- Term `k` of the digit sum: the scaled inverse entry times the difference of the digits
at coordinate `t` of the `k`th nonanchor and of its anchor. -/
noncomputable def digitSummand (y : List Bool) (i t k : ℕ) : ℤ :=
  let e := nonAnchorPos y k
  scaledInvRead y i k * ((stdDigit y e t : ℤ) - stdDigit y (ancOf y e) t)

/-- The integer digit in coordinate `t` of the weight of parameter `i`. -/
noncomputable def parameterDigit (y : List Bool) (i t : ℕ) : ℤ :=
  ∑ k ∈ range (expSize y), digitSummand y i t k

private theorem digitSummand_wordFn {W : List Bool → ℕ} {Y : List Bool → List Bool}
    {I T K : List Bool → ℕ} (hW : UnaryFn W) (hY : Y ∈ FP)
    (hi : UnaryFn I) (ht : UnaryFn T) (hk : UnaryFn K)
    (hWidth : ∀ q, scaledInvWidth (Y q) ≤ W q) :
    WordFn W fun q => digitSummand (Y q) (I q) (T q) (K q) := by
  have hE := nonAnchorPos_ufam.at hY hk
  have hA := ancOf_ufam.at hY hE
  have hI := widenWord hW (scaledInvRead_wordFn hY hi hk)
    (fun q => scaledInvRead_fits (Y q) (I q) (K q)) hWidth
  exact hI.mul ((WordFn.ofNat hW (stdDigit_unary hY hE ht)).sub
    (WordFn.ofNat hW (stdDigit_unary hY hA ht)))

/-- The parameter digits have polynomial-time signed word codes. -/
theorem parameterDigit_wordFn {W : List Bool → ℕ} {Y : List Bool → List Bool}
    {I T : List Bool → ℕ} (hW : UnaryFn W) (hY : Y ∈ FP) (hi : UnaryFn I)
    (ht : UnaryFn T) (hWidth : ∀ q, scaledInvWidth (Y q) ≤ W q) :
    WordFn W fun q => parameterDigit (Y q) (I q) (T q) :=
  WordFn.sum hW (expSize_unary hY) (digitSummand_wordFn hW.lift (fst_comp hY)
    hi.lift ht.lift UnaryFn.index (fun q => hWidth (pairFst q)))

/-- The computed digits are those of the label weights scaled by the determinant magnitude. -/
theorem parameterDigit_of {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hb : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
    (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (p : ℕ)
    (i : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (t : Fin (numLower n)) :
    parameterDigit (primeIn u v w j E p) i t = valDigit (Label.ofData j E) i t := by
  let y := primeIn u v w j E p
  let L := Label.ofData j E
  have htrip : tripOf y = tripleCode u v w := tripOf_primeIn u v w
  have hn0 : 0 < n := by omega
  have hm := expMatRead_primeIn u v w hn hb hu hv j E hL p
  have hI := weight_inv_of_matrix hm.1 hm.2 hL
  obtain ⟨-, -, ha⟩ := rd_primeIn (p := p) (j := j) (E := E) hn hb hu hv y
  have hA : ∀ e < numLower n, ancOf y e = anchorIdx L.anchor e := ha
  have heq : (parameterDigit y i t : ℚ) = (L.weight : ℚ) * L.values stdWeight i t := by
    unfold parameterDigit
    rw [hm.1, ← Fin.sum_univ_eq_sum_range]
    simp only [L, Label.values, hL.card_nonAnchor, dite_eq_left, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    let e := L.nonAnchorAt hL.card_nonAnchor k
    have hPos : nonAnchorPos y k = posIdx n e :=
      nonAnchorPos_of (nOf_of u v w htrip hn0) hA hL.card_nonAnchor k
    have hAnc : ancOf y (posIdx n e) = posIdx n (L.anchor e) :=
      (hA _ (posIdx n e).isLt).trans (anchorIdx_posIdx L.anchor e)
    simp only [digitSummand, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [hPos, hAnc, stdDigit_of u v w htrip hn0 e t, stdDigit_of u v w htrip hn0 (L.anchor e) t,
      hI.2 i k]
    change _ = _ * (_ * (stdWeight e t - stdWeight (L.anchor e) t))
    ring
  unfold valDigit
  rw [← heq, Int.floor_intCast]

end Counting.PrimeChart
