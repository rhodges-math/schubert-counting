module

public import SchubertCounting.Paper.CountingCoeffPathPointInverseSpec
public import SchubertCounting.Paper.CountingCoeffPathPointFactors

/-!
# Exact affine system for a path coefficient

A coefficient is the off-diagonal block in the inverse of a two-state-block
unitriangular matrix. The last coefficient number is reserved for the identity.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra FPNormRank SkewFP LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {s g h : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))

/-- The numbered constant, last-group letter, or terminal identity coefficient. -/
def coeffPointLetterConstant (f : ℕ) : Matrix (Fin s) (Fin s) (F.K z) :=
  if h0 : f = 0 then S.Q₀
  else if hf : f ≤ h then coeffPathLastMatrix S ⟨f - 1, by omega⟩
  else if f = h + 1 then 1 else 0

/-- The only numbered coefficient with any first-group letters is the constant. -/
def coeffPointLetterTrans (f : ℕ) (ℓ : Fin g × Bool) : Matrix (Fin s) (Fin s) (F.K z) :=
  if f = 0 then coeffPathFirstMatrix S ℓ else 0

/-- The two halves of the affine letter system. -/
def coeffPointLetterHalves (f : ℕ) :
    LinSystem (F.K z) (Fin g) (Fin s ⊕ Fin s) (Fin s) (Fin s) where
  Q₀ := fromBlocks 1 (-coeffPointLetterConstant S f) 0 1
  Qℓ ℓ := fromBlocks 0 (-coeffPointLetterTrans S f ℓ) 0 0
  B := fromRows 0 1
  C := fromCols 1 0

/-- Order the two state blocks consecutively as in the packed code. -/
def coeffPointDouble (s : ℕ) : Fin (2 * s) ≃ Fin s ⊕ Fin s :=
  (finCongr (two_mul s)).trans finSumFinEquiv.symm

/-- The affine letter system with the two halves numbered consecutively. -/
def coeffPointLetterLin (f : ℕ) :
    LinSystem (F.K z) (Fin g) (Fin (2 * s)) (Fin s) (Fin s) :=
  reixSys (coeffPointLetterHalves S f) (coeffPointDouble s) (Equiv.refl _) (Equiv.refl _)

private theorem coeffPointDouble_left {i : Fin (2 * s)} (hi : i.val < s) :
    coeffPointDouble s i = Sum.inl ⟨i.val, hi⟩ := by
  unfold coeffPointDouble
  rw [Equiv.trans_apply, finSumFinEquiv_symm_mk]
  exact dite_eq_left hi

private theorem coeffPointDouble_right {i : Fin (2 * s)} (hi : ¬ i.val < s) :
    coeffPointDouble s i = Sum.inr ⟨i.val - s, by have := i.isLt; omega⟩ := by
  unfold coeffPointDouble
  rw [Equiv.trans_apply, finSumFinEquiv_symm_mk]
  exact dite_eq_right hi

private theorem coeffPointLetterRead (f : ℕ) (hf : f ≠ 0) (hh : f ≤ h) (i j : Fin s) :
    sysReadS F z (sysCode F z S) s 1 1 (2 * (g + (f - 1)) + 1) i j =
      F.enc z (coeffPathLastMatrix S ⟨f - 1, by omega⟩ i j) := by
  have he : 2 * (g + (f - 1)) + 1 = letIdx (Fin.natAdd g (⟨f - 1, by omega⟩ : Fin h), true) + 1 :=
      rfl
  rw [he, coeffRead_state S (Nat.add_lt_add_right (letIdx_lt _) 1), coeffStateSlot_letter]
  rfl

private theorem coeffPointLetterAffineRead (f l : ℕ) (hl : l < 2 * g + 1) (i j : Fin s) :
    (if f = 0 then F.negC z (sysReadS F z (sysCode F z S) s 1 1 l i j)
     else if l = 0 ∧ f ≤ h then
       F.negC z (sysReadS F z (sysCode F z S) s 1 1 (2 * (g + (f - 1)) + 1) i j)
     else if l = 0 ∧ f = h + 1 ∧ i.val = j.val then F.negC z (F.one z)
     else F.zero z) =
      F.enc z (if l = 0 then -coeffPointLetterConstant S f i j
        else if hl' : l - 1 < 2 * g then -coeffPointLetterTrans S f (letOf (l - 1) hl') i j
        else 0) := by
  by_cases h0 : l = 0
  · subst l
    by_cases hf : f = 0
    · rw [ite_eq_left hf, ite_eq_left rfl, coeffPointLetterConstant, dite_eq_left hf,
        coeffRead_state S (by omega), coeffStateSlot_zero, F.negC_enc]
    · rw [ite_eq_right hf, ite_eq_left rfl, coeffPointLetterConstant, dite_eq_right hf]
      by_cases hF : f ≤ h
      · rw [ite_eq_left ⟨rfl, hF⟩, dite_eq_left hF, coeffPointLetterRead S f hf hF,
          F.negC_enc]
      · rw [ite_eq_right (fun hc => hF hc.2), dite_eq_right hF]
        simp only [true_and, ← Fin.ext_iff, F.one_eq, F.zero_eq, F.negC_enc]
        split_ifs <;> simp_all [Matrix.one_apply]
  · rw [ite_eq_right h0, dite_eq_left (by omega : l - 1 < 2 * g)]
    by_cases hf : f = 0
    · rw [ite_eq_left hf, coeffPointLetterTrans, ite_eq_left hf,
        coeffRead_state S (show l < 2 * (g + h) + 1 by omega), F.negC_enc, coeffStateSlot,
        ite_eq_right h0, dite_eq_left (by omega : l - 1 < 2 * (g + h))]
      rfl
    · simp [hf, h0, coeffPointLetterTrans, F.zero_eq]

private theorem coeffPointLetterEnt_eq (f : ℕ) {l i j : ℕ}
    (hl : l < 2 * g + 1) (hi : i < 2 * s + s) (hj : j < 2 * s + s) :
    coeffPointLetterEntS F z (sysCode F z S) s g h f l i j =
      F.enc z (bordAt F z (coeffPointLetterLin S f) l i j) := by
  unfold coeffPointLetterEntS
  by_cases hi₂ : i < 2 * s <;> by_cases hj₂ : j < 2 * s
  · let I : Fin (2 * s) := ⟨i, hi₂⟩
    let J : Fin (2 * s) := ⟨j, hj₂⟩
    rw [coeffBordAt_state _ l I J, coeffStateSlot]
    by_cases hi₁ : i < s <;> by_cases hj₁ : j < s
    · have hI := coeffPointDouble_left (i := I) hi₁
      have hJ := coeffPointDouble_left (i := J) hj₁
      simp only [hi₁, hj₁, ite_true, coeffPointLetterLin, reixSys, Matrix.submatrix_apply,
        hI, hJ, coeffPointLetterHalves, fromBlocks_apply₁₁, Matrix.zero_apply]
      simp only [Matrix.one_apply, Fin.ext_iff, F.one_eq, F.zero_eq]
      dsimp only [I, J]
      split_ifs <;> simp_all
    · have hI := coeffPointDouble_left (i := I) hi₁
      have hJ := coeffPointDouble_right (i := J) hj₁
      simp only [hi₁, hj₁, hj₂, ite_true, ite_false, coeffPointLetterLin, reixSys,
        Matrix.submatrix_apply, hI, hJ, coeffPointLetterHalves, fromBlocks_apply₁₂,
            Matrix.neg_apply]
      exact coeffPointLetterAffineRead S f l hl ⟨i, hi₁⟩ ⟨j - s, by omega⟩
    · have hI := coeffPointDouble_right (i := I) hi₁
      have hJ := coeffPointDouble_left (i := J) hj₁
      simp only [hi₁, hi₂, hj₁, hj₂, ite_true, ite_false, coeffPointLetterLin, reixSys,
        Matrix.submatrix_apply, hI, hJ, coeffPointLetterHalves, fromBlocks_apply₂₁,
        Matrix.zero_apply, F.one_eq, F.negC_enc, F.zero_eq]
      have hne : i ≠ j := by omega
      simp [hne, Nat.not_le_of_lt hj₂]
    · have hI := coeffPointDouble_right (i := I) hi₁
      have hJ := coeffPointDouble_right (i := J) hj₁
      have he : i - s = j - s ↔ i = j := by omega
      simp only [hi₁, hi₂, ite_true, ite_false, coeffPointLetterLin, reixSys,
        Matrix.submatrix_apply, hI, hJ, coeffPointLetterHalves, fromBlocks_apply₂₂,
        Matrix.one_apply, Fin.ext_iff, Matrix.zero_apply, F.one_eq, F.negC_enc, F.zero_eq]
      dsimp only [I, J]
      simp only [he, Nat.not_le_of_lt hj₂, false_and, ite_false]
      split_ifs <;> simp_all
  · let I : Fin (2 * s) := ⟨i, hi₂⟩
    let J : Fin s := ⟨j - 2 * s, by omega⟩
    have hJ : 2 * s + J.val = j := by dsimp [J]; omega
    have hL : 2 * s ≤ j := by omega
    have hne : i ≠ j := by omega
    rw [← hJ, coeffBordAt_input _ l I J, hJ]
    by_cases hi₁ : i < s
    · have hI := coeffPointDouble_left (i := I) hi₁
      have hj₁ : ¬ j < s := by omega
      simp [hi₁, hj₁, hj₂, coeffPointLetterLin, reixSys, hI, coeffPointLetterHalves, F.zero_eq]
    · have hI := coeffPointDouble_right (i := I) hi₁
      simp only [hi₁, hi₂, hne, and_false, hL, true_and, ite_true, ite_false, coeffPointLetterLin,
        reixSys, Matrix.submatrix_apply, hI, Equiv.refl_apply, coeffPointLetterHalves,
            fromRows_apply_inr,
        Matrix.one_apply, Fin.ext_iff, F.one_eq, F.negC_enc, F.zero_eq]
      dsimp only [I, J]
      split_ifs <;> simp_all
  · let I : Fin s := ⟨i - 2 * s, by omega⟩
    let J : Fin (2 * s) := ⟨j, hj₂⟩
    have hI : 2 * s + I.val = i := by dsimp [I]; omega
    have hi₁ : ¬ i < s := by omega
    rw [← hI, coeffBordAt_output _ l I J, hI]
    by_cases hj₁ : j < s
    · have hJ := coeffPointDouble_left (i := J) hj₁
      simp only [hi₁, hi₂, hj₁, true_and, ite_false, coeffPointLetterLin, reixSys,
        Matrix.submatrix_apply, Equiv.refl_apply, hJ, coeffPointLetterHalves, fromCols_apply_inl,
        Matrix.one_apply, Fin.ext_iff, F.one_eq, F.zero_eq]
      dsimp only [I, J]
      split_ifs <;> simp_all
    · have hJ := coeffPointDouble_right (i := J) hj₁
      simp [hi₁, hi₂, hj₁, coeffPointLetterLin, reixSys, hJ, coeffPointLetterHalves, F.zero_eq]
  · let I : Fin s := ⟨i - 2 * s, by omega⟩
    let J : Fin s := ⟨j - 2 * s, by omega⟩
    have hI : 2 * s + I.val = i := by dsimp [I]; omega
    have hJ : 2 * s + J.val = j := by dsimp [J]; omega
    have hi₁ : ¬ i < s := by omega
    have hj₁ : ¬ j < s := by omega
    rw [← hI, ← hJ, coeffBordAt_corner, hI, hJ]
    simp [hi₁, hi₂, hj₁, F.zero_eq]

/-- The coded coefficient factor is the corresponding unitriangular affine system. -/
theorem coeffPointLetterS_eq (f : ℕ) :
    coeffPointLetterS F z (sysCode F z S) s g h f = sysCode F z (coeffPointLetterLin S f) :=
  coeffEncodeBorders _ _ fun _ hl _ hi _ hj => coeffPointLetterEnt_eq S f hl hi hj

end Counting
