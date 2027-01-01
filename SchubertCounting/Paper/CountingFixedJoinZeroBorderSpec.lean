module

public import SchubertCounting.Paper.CountingFixedJoinZeroPencilSpec

/-! # The affine packet code of a zero-cost row border -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra Matrix LinearProgramming

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY : ℕ}

private theorem numberedAffine_succ (k : Fin (l + r)) :
    productAffineLetterEnum l r k.succ = some (finSumFinEquiv.symm k) := by
  have h := productAffineLetterEnum_succ (finSumFinEquiv.symm k)
  rwa [Equiv.apply_symm_apply] at h

private theorem affineBorderEntryS_code
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z)) (u v : Fin s → F.K z)
    (k : Fin (l + r + 1)) (i j : Fin (s + 1)) :
    affineBorderEntryS F z (productAffineCode F C) (productVectorCode F u) (productVectorCode F v)
      s k.val i.val j.val =
          F.enc z (productOrderBorder C u v (productAffineLetterEnum l r k) i j) := by
  have hLeft (i j : Fin s) :
      affineBorderEntryS F z (productAffineCode F C) (productVectorCode F u) (productVectorCode F v)
        s k.val i.val j.val = F.enc z (productOrderBorder C u v (productAffineLetterEnum l r k)
          i.castSucc j.castSucc) := by
    simp only [affineBorderEntryS, i.isLt, j.isLt, and_self, ite_true, productOrderBorder,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castSucc, fromBlocks_apply₁₁]
    exact affineCoefficientS_productAffineCode F C k i j
  revert j
  refine Fin.lastCases ?_ ?_ i
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [affineBorderEntryS, productOrderBorder, F.zero_eq]
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp [affineBorderEntryS, j.isLt, productOrderBorder, productVectorCode_entry F u j]
      · simp [affineBorderEntryS, productOrderBorder, numberedAffine_succ, F.zero_eq]
  · intro i j
    refine Fin.lastCases ?_ (fun j => hLeft i j) j
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [affineBorderEntryS, i.isLt, productOrderBorder, productVectorCode_entry F v i]
    · simp [affineBorderEntryS, productOrderBorder, numberedAffine_succ, F.zero_eq]

/-- The numbered packet writer for the row border stores the affine border. -/
theorem productBorderCodeS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z)) (u v : Fin s → F.K z)
    (eX : Fin hX) (eY : Fin hY) :
    productBorderCodeS F z (productAffineCode F C) (productVectorCode F u) (productVectorCode F v)
      (productShapeOf (l := l) (r := r) eX eY) s =
          productAffineCode F (productOrderBorder C u v) := by
  unfold productBorderCodeS
  conv_rhs => unfold productAffineCode FPNormRank.subCode
  simp only [productShapeOf, Nat.mul_assoc]
  let n := s + 1
  have hn : 0 < n := Nat.succ_pos _
  refine List.flatMap_congr fun t ht => ?_
  have ht' : t < (l + r + 1) * (n * n) := List.mem_range.mp ht
  let k : Fin (l + r + 1) := ⟨t / (n * n), (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)).mpr ht'⟩
  let i : Fin n := ⟨t % (n * n) / n, by rw [Nat.mod_mul_right_div_self]; exact Nat.mod_lt _ hn⟩
  let j : Fin n := ⟨t % (n * n) % n, Nat.mod_lt _ hn⟩
  have hk : t / n / n = k.val := Nat.div_div_eq_div_mul _ _ _
  have hi : t / n % n = i.val := (Nat.mod_mul_right_div_self _ _ _).symm
  have hj : t % n = j.val := (Nat.mod_mod_of_dvd t (dvd_mul_right n n)).symm
  change fitTo (F.w z) (affineBorderEntryS F z (productAffineCode F C) (productVectorCode F u)
    (productVectorCode F v) s (t / n / n) (t / n % n) (t % n)) =
      F.enc z (FPNormRank.yAt
          (productOrderBorder C u v ∘ productAffineLetterEnum l r) k.val i.val j.val)
  rw [hk, hi, hj, affineBorderEntryS_code F C u v k i j, fitTo_of_length (F.length_enc _ _)]
  have hb : k.val < l + r + 1 ∧ i.val < s + 1 ∧ j.val < s + 1 := ⟨k.isLt, i.isLt, j.isLt⟩
  have hk' : (⟨k.val, hb.1⟩ : Fin (l + r + 1)) = k := Fin.ext rfl
  have hi' : (⟨i.val, hb.2.1⟩ : Fin (s + 1)) = i := Fin.ext rfl
  have hj' : (⟨j.val, hb.2.2⟩ : Fin (s + 1)) = j := Fin.ext rfl
  simp only [FPNormRank.yAt, dite_eq_left hb, Function.comp_apply, hk', hi', hj']

end Counting.FixedJoin