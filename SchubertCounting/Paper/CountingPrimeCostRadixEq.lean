module

public import SchubertCounting.Paper.CountingPrimeCostRadix
public import SchubertCounting.Paper.CountingPrimeCostBound

/-! # The integer costs read from a prime input

The flat scan of the digits is the scan of all pairs of parameters and value coordinates.
It therefore reads the magnitude in the cost radix. Reading the two digit lists in
this radix gives the costs of the parameters and of the target positions.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming VecVer Finset Matrix BruhatIntervals.TypeA

/-- The size read for the square is the number of its coordinates. -/
theorem costSqSize_of {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool}
    (hy : tripOf y = tripleCode u v w) (hn : 0 < n) :
    costSqSize y = sqSize (Fin.revPerm * v) (Fin.revPerm * w) :=
  (card_primeVar_of u v w hy hn).symm

private theorem digitMaxRead_of_data {n d W : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}
    {y : List Bool} (hn : 0 < n) (hL : L.IsLabel z) (hN : nOf y = n) (hSize : expSize y = d)
    (hWeight : weightRead y = (L.weight : ℤ))
    (hDigit : ∀ (i : Fin d) (t : Fin (numLower n)), parameterDigit y i t = valDigit L i t)
    (hW : digitBits n + 3 ≤ W) : digitMaxRead y W = digitMax L := by
  let key : Fin (d * numLower n) ≃ Fin d × Fin (numLower n) := finProdFinEquiv.symm
  have hRead (k : Fin (d * numLower n)) :
      parameterDigit y (k.val / numLower n) (k.val % numLower n) =
        valDigit L (key k).1 (key k).2 :=
    hDigit (key k).1 (key k).2
  have hMax : digitMax L ≤ 2 ^ digitBits n := digitMax_le_pow hL hn
  have hw : |weightRead y| ≤ (2 : ℤ) ^ digitBits n := by
    rw [hWeight, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (weight_le_digitMax (L := L)).trans hMax
  have hd (k : ℕ) (hk : k < expSize y * numLower (nOf y)) :
      |parameterDigit y (k / numLower (nOf y)) (k % numLower (nOf y))| ≤ (2 : ℤ) ^ digitBits n :=
    by
      have hk' : k < d * numLower n := by simpa only [hSize, hN] using hk
      let p := key ⟨k, hk'⟩
      rw [hN, hRead ⟨k, hk'⟩, Int.abs_eq_natAbs]
      exact_mod_cast (natAbs_valDigit_le (L := L) p.1 p.2).trans hMax
  have hSup : ((range (d * numLower n)).sup (fun k =>
      (parameterDigit y (k / numLower n) (k % numLower n)).natAbs)) = digitSup L := by
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      let x : Fin (d * numLower n) := ⟨k, mem_range.1 hk⟩
      change (parameterDigit y (x.val / numLower n) (x.val % numLower n)).natAbs ≤ _
      rw [hRead x]
      exact le_sup (f := fun p : Fin d × Fin (numLower n) => (valDigit L p.1 p.2).natAbs)
        (mem_univ (key x))
    · refine Finset.sup_le fun p _ => ?_
      let k := key.symm p
      have hk : key k = p := key.apply_symm_apply p
      have he := hRead k
      rw [hk] at he
      rw [← he]
      exact le_sup (f := fun j => (parameterDigit y (j / numLower n)
        (j % numLower n)).natAbs) (mem_range.2 k.isLt)
  rw [digitMaxRead_eq y hW hw hd, digitPrefixMax, hN, hSize, hWeight, hSup]
  simp only [digitMax, Nat.cast_max, Nat.cast_one, Int.ofNat_eq_natCast]

section Input

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w)
  (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (p : ℕ)

include hn hb hu hv hL

private theorem weightRead_primeIn : weightRead (primeIn u v w j E p) = (Label.ofData j E).weight :=
  let h := expMatRead_primeIn u v w hn hb hu hv j E hL p
  (weight_inv_of_matrix h.1 h.2 hL).1

private theorem radixReadInt_primeIn {W : ℕ} (hW : digitBits n + 3 ≤ W) :
    radixReadInt (primeIn u v w j E p) W = costRadix (sqSize (Fin.revPerm * v) (Fin.revPerm * w))
      (Label.ofData j E) := by
  have hpos : 0 < n := by omega
  have htrip : tripOf (primeIn u v w j E p) = tripleCode u v w := tripOf_primeIn u v w
  have hN := nOf_of u v w htrip hpos
  have hS := costSqSize_of u v w htrip hpos
  have hSize := (expMatRead_primeIn u v w hn hb hu hv j E hL p).1
  have hWeight := weightRead_primeIn u v w hn hb hu hv j E hL p
  have hm := digitMaxRead_of_data hpos hL hN hSize hWeight
    (parameterDigit_of u v w hn hb hu hv j E hL p) hW
  simp only [radixReadInt, hN, hS, hm, costRadix]

end Input

end Counting.PrimeChart
