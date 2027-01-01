module

public import SchubertCounting.Paper.CountingFixedJoinZeroPencilSpec
public import SchubertCounting.Paper.CountingJoinCongruenceExactCode

/-! # Correctness of the inverse-output packet at zero costs -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra CanonFP Matrix LinearProgramming

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY : ℕ}

private theorem repeatProductColumnEntryS_enc {α : Type*} [DecidableEq α] {n : ℕ}
    (e : Fin n ≃ α) (v : Fin s → F.K z) (i : Fin (s * n)) (j : Fin n) :
    (if i.val % n = j.val then F.blk z (productVectorCode F v) (i.val / n) else F.zero z) =
      F.enc z (repeatCol v (coefficientProductIndex (Equiv.refl (Fin s)) e i) (e j)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have h := FieldCode.div_mod_pos (a := a.val) b.isLt
  have he : e b = e j ↔ b.val = j.val :=
    ⟨fun q => congrArg Fin.val (e.injective q), fun q => congrArg e (Fin.ext q)⟩
  rw [coefficientProductIndex_pair, productFinIndex_val, h.1, h.2]
  simp only [repeatCol, of_apply, he, Equiv.refl_apply, productVectorCode_entry F v a, F.zero_eq]
  split_ifs <;> rfl

private theorem repeatProductRowEntryS_enc {α : Type*} [DecidableEq α] {n : ℕ}
    (e : Fin n ≃ α) (u : Fin s → F.K z) (i : Fin n) (j : Fin (s * n)) :
    (if i.val = j.val % n then F.blk z (productVectorCode F u) (j.val / n) else F.zero z) =
      F.enc z (repeatRow u (e i) (coefficientProductIndex (Equiv.refl (Fin s)) e j)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  have h := FieldCode.div_mod_pos (a := a.val) b.isLt
  have he : e i = e b ↔ i.val = b.val :=
    ⟨fun q => congrArg Fin.val (e.injective q), fun q => congrArg e (Fin.ext q)⟩
  rw [coefficientProductIndex_pair, productFinIndex_val, h.1, h.2]
  simp only [repeatRow, of_apply, he, Equiv.refl_apply, productVectorCode_entry F u a, F.zero_eq]
  split_ifs <;> rfl

/-- The repeated column on codes is the code of the repeated column. -/
theorem repeatProductColumnS_enc {α : Type*} [DecidableEq α] {n : ℕ}
    (e : Fin n ≃ α) (v : Fin s → F.K z) :
    repeatProductColumnS F z (productVectorCode F v) s n =
      congruenceMatrixCode (coefficientProductIndex (Equiv.refl (Fin s)) e) e (repeatCol v) := by
  unfold repeatProductColumnS congruenceMatrixCode FieldCode.matEnc
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht'
  let i : Fin (s * n) := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht'⟩
  let j : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
  change fitTo (F.w z) (if i.val % n = j.val then F.blk z (productVectorCode F v) (i.val / n)
    else F.zero z) = _
  rw [repeatProductColumnEntryS_enc F e v i j, fitTo_of_length (F.length_enc _ _)]
  have hb : t / n < s * n ∧ t % n < n := ⟨i.isLt, j.isLt⟩
  have hi : (⟨t / n, hb.1⟩ : Fin (s * n)) = i := Fin.ext rfl
  have hj : (⟨t % n, hb.2⟩ : Fin n) = j := Fin.ext rfl
  simp only [padRect, dite_eq_left hb, Matrix.submatrix_apply, hi, hj]

/-- The repeated row on codes is the code of the repeated row. -/
theorem repeatProductRowS_enc {α : Type*} [DecidableEq α] {n : ℕ}
    (e : Fin n ≃ α) (u : Fin s → F.K z) :
    repeatProductRowS F z (productVectorCode F u) s n =
      congruenceMatrixCode e (coefficientProductIndex (Equiv.refl (Fin s)) e) (repeatRow u) := by
  unfold repeatProductRowS congruenceMatrixCode FieldCode.matEnc
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hn : 0 < s * n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht'
  let i : Fin n := ⟨t / (s * n), (Nat.div_lt_iff_lt_mul hn).mpr ht'⟩
  let j : Fin (s * n) := ⟨t % (s * n), Nat.mod_lt t hn⟩
  change fitTo (F.w z) (if i.val = j.val % n then F.blk z (productVectorCode F u) (j.val / n)
    else F.zero z) = _
  rw [repeatProductRowEntryS_enc F e u i j, fitTo_of_length (F.length_enc _ _)]
  have hb : t / (s * n) < n ∧ t % (s * n) < s * n := ⟨i.isLt, j.isLt⟩
  have hi : (⟨t / (s * n), hb.1⟩ : Fin n) = i := Fin.ext rfl
  have hj : (⟨t % (s * n), hb.2⟩ : Fin (s * n)) = j := Fin.ext rfl
  simp only [padRect, dite_eq_left hb, Matrix.submatrix_apply, hi, hj]

/-- Solving and contracting the repeated row and column produces the typed zero-cost output. -/
theorem productZeroOutputS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → F.K z) (x : JoinPoint (Fin l))
    (y : JoinPoint (Fin r)) :
    productZeroOutputS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) (productVectorCode F u) (productVectorCode F v)
      (productShapeOf (l := l) (r := r) eX eY) s x.codeIndex y.codeIndex =
      congruenceMatrixCode (productJoinIndexEnum (hX := hX) (hY := hY) (x, y))
        (productJoinIndexEnum (hX := hX) (hY := hY) (x, y))
            (productZeroOutput C TX TY eX eY u v (x, y)) := by
  let e := productJoinIndexEnum (hX := hX) (hY := hY) (x, y)
  let f := productPencilIndex s hX hY x y
  unfold productZeroOutputS
  rw [productZeroPencilS_enc F C TX TY eX eY x y]
  simp only [productShapeOf, joinPointSizeS_eq]
  rw [repeatProductColumnS_enc F e v, repeatProductRowS_enc F e u]
  exact congruenceReadS_matrix_exact F f f e e _ _ _

end Counting.FixedJoin