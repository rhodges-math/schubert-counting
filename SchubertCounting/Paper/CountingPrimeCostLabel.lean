module

public import SchubertCounting.Paper.CountingPrimeCostInv

/-! # Reading the exponent matrix and its scaled inverse

On a valid label the coefficient array is the exponent matrix. Its determinant magnitude and
scaled inverse give the integer digits of the parameter weights.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity Encodings Sandwich LinearProgramming BruhatIntervals.TypeA

private theorem expMatRead_of_eq {x : List Bool} (hv : ValidPermutationTriple (icode x))
    {n : ℕ} (hr : rk x = n) (u v w : Equiv.Perm (Fin n))
    (hperm : ∀ k i, (perm x hv k i).val = (![u, v, w] k (Fin.cast hr i)).val)
    (hn : n ≠ 1) (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hw : (permutationCoxeterSystem n).BruhatLE v w)
    (j : LowerPos n → LowerPos n)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
    (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (p : ℕ) :
    let y := pair (pair x (labelCode j E)) (List.replicate p true)
    expSize y = numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ∧
      ∀ i k : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)),
        expMatRead y i.val k.val = (Label.ofData j E).exponentMatrix i k := by
  subst hr
  have h0 : perm x hv 0 = u := Equiv.ext fun i => Fin.ext (by simpa using hperm 0 i)
  have h1 : perm x hv 1 = v := Equiv.ext fun i => Fin.ext (by simpa using hperm 1 i)
  have h2 : perm x hv 2 = w := Equiv.ext fun i => Fin.ext (by simpa using hperm 2 i)
  subst u v w
  have hb : invCount x 2 = invCount x 0 + invCount x 1 := by
    have l0 : invCount x 0 = _ := invCount_eq_length hv 0
    have l1 : invCount x 1 = _ := invCount_eq_length hv 1
    have l2 : invCount x 2 = _ := invCount_eq_length hv 2
    rw [l0, l1, l2]
    exact hbal
  let hx : TripleOK x := ⟨hv, hn, hb, (bruhatTest_iff hv 0).2 hu, (bruhatTest_iff hv 1).2 hw⟩
  have hN : Fintype.card (Label.ofAnchor
      (d := dimP x hx.valid) j).NonAnchor = dimP x hx.valid :=
    (card_nonAnchor_eq (Label.ofData j E)).symm.trans hL.card_nonAnchor
  have hEx := exponentMatrix_ofData j E hN
  have hE : ∀ t < dimW x * dimW x, (rowMajor E t).natAbs ≤ numCls x := fun t _ => by
    rw [← hx.card_allowedPos, ← hEx]
    exact natAbs_rowMajor_le (fun i k => abs_exponentMatrix_le hL i k) t
  simp only [expSize, expMatRead_apply, tripOf, pairFst_pair, pairSnd_pair]
  refine ⟨hx.dimP_eq.symm, fun i k => ?_⟩
  rw [entMat, ← hx.dimP_eq, hEx]
  exact (entRead_check hx E hE (rowMajor_index hx E i k).2).trans (rowMajor_index hx E i k).1

/-- The matrix and dimension read from a valid prime input are the label's exponent data. -/
theorem expMatRead_primeIn {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hb : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hw : (permutationCoxeterSystem n).BruhatLE v w)
    (j : LowerPos n → LowerPos n)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
    (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (p : ℕ) :
    let y := primeIn u v w j E p
    expSize y = numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ∧
      ∀ i k : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)),
        expMatRead y i.val k.val =
        (Label.ofData j E).exponentMatrix i k :=
  expMatRead_of_eq (valid_tripleCode u v w (by omega)) (rk_tripleCode u v w (by omega)) u v w
    (perm_tripleCode u v w (by omega)) (by omega) hb hu hw j E hL p

/-- Correct reading of the exponent matrix gives its determinant magnitude and scaled inverse. -/
theorem weight_inv_of_matrix {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}
    {y : List Bool} (hd : expSize y = d)
    (hm : ∀ i j : Fin d, expMatRead y i j = L.exponentMatrix i j) (hL : L.IsLabel z) :
    weightRead y = L.weight ∧ ∀ i j : Fin d,
      (scaledInvRead y i j : ℚ) =
        (L.weight : ℚ) * (L.exponentMatrix.map (Int.cast : ℤ → ℚ))⁻¹ i j := by
  subst d
  let B : Matrix (Fin (expSize y)) (Fin (expSize y)) ℤ :=
    Matrix.of fun i j => expMatRead y i j
  have he : B = L.exponentMatrix := Matrix.ext hm
  have hB : B.det ≠ 0 := by rw [he]; exact hL.det_ne
  have hW : weightRead y = L.weight := by
    rw [weightRead_of_regular hB]
    change (B.det.natAbs : ℤ) = L.weight
    rw [he, Label.weight]
  refine ⟨hW, fun i j => ?_⟩
  rw [scaledInvRead_of_regular hB, hW]
  change (↑(↑L.weight : ℤ) : ℚ) * (B.map (Int.cast : ℤ → ℚ))⁻¹ i j =
    (L.weight : ℚ) * (L.exponentMatrix.map (Int.cast : ℤ → ℚ))⁻¹ i j
  rw [he, Int.cast_natCast]

end Counting.PrimeChart
