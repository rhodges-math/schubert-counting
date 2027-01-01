module

public import SchubertCounting.Paper.CountingCoeffPathColumnWriter
public import SchubertCounting.Paper.CountingCoeffPathBorderSlots

/-!
# Constant endpoints of a coded path product

Padding uses the identity output. The right endpoint instead inserts the input
vector of the original presentation into the first output column.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {g h s n : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))

/-- An identity state square with the selected input or identity output. -/
def coeffPathInputLin (g : ℕ) (input : Bool) :
    LinSystem (F.K z) (Fin g) (Fin n) (Fin s) (Fin s) where
  Q₀ := 1
  Qℓ := fun _ => 0
  B := Matrix.of fun i j => if i.val = j.val then 1 else 0
  C := Matrix.of fun i j => if input then
    if j.val = 0 then S.B i 0 else 0
    else if i.val = j.val then 1 else 0

private theorem coeffPathOriginalInput (i : Fin s) :
    sysReadS F z (sysCode F z S) s 1 1 0 i s = F.enc z (-S.B i 0) := by
  have hi : i.val < s + 1 := i.isLt.trans_le (Nat.le_succ _)
  rw [sysReadS_code S (by omega) hi (Nat.lt_succ_self _)]
  exact congrArg (F.enc z) (coeffBordAt_input S 0 i 0)

private theorem coeffPathInputEnt_eq (input : Bool) {l i j : ℕ}
    (hi : i < n + s) (hj : j < n + s) :
    coeffPathInputEntS F z (sysCode F z S) s n l i j input =
      F.enc z (bordAt F z (coeffPathInputLin (n := n) S g input) l i j) := by
  unfold coeffPathInputEntS
  by_cases hi' : i < n <;> by_cases hj' : j < n
  · rw [coeffBordAt_state _ l ⟨i, hi'⟩ ⟨j, hj'⟩, coeffStateSlot]
    simp only [hi', hj', ite_true, Nat.not_le_of_lt hj', false_and, ite_false,
      coeffPathInputLin, Matrix.one_apply, Fin.ext_iff, Matrix.zero_apply, F.one_eq, F.zero_eq]
    split_ifs <;> rfl
  · let I : Fin n := ⟨i, hi'⟩
    let J : Fin s := ⟨j - n, by omega⟩
    have he : n + J.val = j := by dsimp [J]; omega
    have hge : n ≤ j := by omega
    have hne : i ≠ j := by omega
    rw [← he, coeffBordAt_input _ l I J, he]
    simp only [hi', hne, hge, true_and, ite_true, ite_false, F.one_eq, F.negC_enc, F.zero_eq,
      coeffPathInputLin, Matrix.of_apply]
    dsimp only [I, J]
    split_ifs <;> simp_all
  · let I : Fin s := ⟨i - n, by omega⟩
    let J : Fin n := ⟨j, hj'⟩
    have he : n + I.val = i := by dsimp [I]; omega
    rw [← he, coeffBordAt_output _ l I J, he]
    simp only [hi', hj', ite_true, ite_false, coeffPathInputLin, Matrix.of_apply]
    have hPort := coeffPathOriginalInput S I
    change sysReadS F z (sysCode F z S) s 1 1 0 (i - n) s = _ at hPort
    rw [hPort, F.negC_enc, neg_neg]
    simp only [F.zero_eq, F.one_eq]
    dsimp only [I, J]
    split_ifs <;> simp_all
  · let I : Fin s := ⟨i - n, by omega⟩
    let J : Fin s := ⟨j - n, by omega⟩
    have he₁ : n + I.val = i := by dsimp [I]; omega
    have he₂ : n + J.val = j := by dsimp [J]; omega
    rw [← he₁, ← he₂, coeffBordAt_corner, he₁, he₂]
    simp [hi', hj', F.zero_eq]

/-- The coded input factor is the constant system with the indicated endpoint. -/
theorem coeffPathInputS_eq (n : ℕ) (input : Bool) :
    coeffPathInputS F z (sysCode F z S) g s n input =
      sysCode F z (coeffPathInputLin (n := n) S g input) :=
  coeffEncodeBorders _ _ fun _ _ _ hi _ hj => coeffPathInputEnt_eq S input hi hj

/-- The identity state matrix is full at every first-group cost. -/
theorem coeffPathInputLin_square (w : Fin g → ℤ) (input : Bool) :
    (coeffPathInputLin (n := n) S g input).square w = 1 := by
  refine Matrix.ext fun i j => ?_
  change affSeries w ((1 : Matrix (Fin n) (Fin n) (F.K z)) i j) (fun _ => 0) = _
  simp only [affSeries, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- With sufficient padding, the endpoint output is either the identity or the
original input vector in its first column. -/
theorem coeffPathInputLin_value (w : Fin g → ℤ) (input : Bool) (hn : s ≤ n) :
    let T := coeffPathInputLin (n := n) S g input
    let E := SeriesField (F.K z) (Fin g) w
    T.outMat w * (1 : Matrix (Fin n) (Fin n) E) * T.inMat w =
      if input then Matrix.of fun i j =>
        if j.val = 0 then algebraMap (F.K z) E (S.B i 0) else 0 else 1 := by
  dsimp only
  rw [Matrix.mul_one]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  let J : Fin n := Fin.castLE hn j
  rw [Finset.sum_eq_single J]
  · change algebraMap (F.K z) _ ((coeffPathInputLin S g input).C i J) *
        algebraMap (F.K z) _ ((coeffPathInputLin S g input).B J j) = _
    have hJ : J.val = j.val := rfl
    have hB : (coeffPathInputLin S g input).B J j = 1 := by
      change (if J.val = j.val then 1 else 0) = _
      rw [ite_eq_left hJ]
    rw [hB, map_one, mul_one]
    cases input
    · change algebraMap (F.K z) _ (if i.val = J.val then 1 else 0) =
        (1 : Matrix (Fin s) (Fin s) (SeriesField (F.K z) (Fin g) w)) i j
      rw [hJ, Matrix.one_apply]
      simp only [← Fin.ext_iff]
      split_ifs <;> simp
    · change algebraMap (F.K z) _ (if J.val = 0 then S.B i 0 else 0) =
        (if j.val = 0 then algebraMap (F.K z) (SeriesField (F.K z) (Fin g) w) (S.B i 0) else 0)
      rw [hJ]
      split_ifs <;> simp
  · intro k _ hk
    have he : k.val ≠ j.val := fun h => hk (Fin.ext h)
    simp [LinSystem.inMat, coeffPathInputLin, he]
  · simp

end Counting
