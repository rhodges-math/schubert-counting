module

public import SchubertCounting.Paper.CountingCoeffPathBorderSlots

/-!
# Exact code of a substituted inverse copy block

The square evaluates the last group at the selected tuple. Its input and output
ports select the requested copies in the inverse.
-/

@[expose] public section

namespace Counting

open FPLinearAlgebra FPNormRank SkewFP LeadingCode Matrix

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (Y : Fin h → Matrix (Fin d) (Fin d) (F.K z))

/-- The positive last-group coefficient at a given letter. -/
def coeffPathLastMatrix (f : Fin h) : Matrix (Fin s) (Fin s) (F.K z) :=
  S.Qℓ (Fin.natAdd g f, true)

/-- The coefficients of the original square restricted to the first signed alphabet. -/
def coeffPathFirstMatrix (ℓ : Fin g × Bool) : Matrix (Fin s) (Fin s) (F.K z) :=
  S.Qℓ (Fin.castLE (Nat.le_add_right g h) ℓ.1, ℓ.2)

/-- The system of the inverse copy block before numbering its states. -/
def coeffPointInverseBlockPair (a b : Fin d) :
    LinSystem (F.K z) (Fin g) (Fin s × Fin d) (Fin s) (Fin s) where
  Q₀ := Matrix.of fun (i : Fin s × Fin d) (j : Fin s × Fin d) =>
    (if i.2 = j.2 then S.Q₀ i.1 j.1 else 0) + ∑ f, coeffPathLastMatrix S f i.1 j.1 * Y f i.2 j.2
  Qℓ ℓ := Matrix.of fun (i : Fin s × Fin d) (j : Fin s × Fin d) =>
    if i.2 = j.2 then coeffPathFirstMatrix S ℓ i.1 j.1 else 0
  B := Matrix.of fun (i : Fin s × Fin d) (j : Fin s) => if i.1 = j ∧ i.2 = b then 1 else 0
  C := Matrix.of fun (i : Fin s) (j : Fin s × Fin d) => if i = j.1 ∧ j.2 = a then 1 else 0

/-- The inverse-block system uses the order of its packed state pairs. -/
def coeffPointInverseBlockLin (a b : Fin d) :
    LinSystem (F.K z) (Fin g) (Fin (s * d)) (Fin s) (Fin s) :=
  reixSys (coeffPointInverseBlockPair S Y a b) finProdFinEquiv.symm (Equiv.refl _) (Equiv.refl _)

private theorem coeffPointLastRead (f : Fin h) (i j : Fin s) :
    sysReadS F z (sysCode F z S) s 1 1 (2 * (g + f.val) + 1) i j =
      F.enc z (coeffPathLastMatrix S f i j) := by
  have he : 2 * (g + f.val) + 1 = letIdx (Fin.natAdd g f, true) + 1 := rfl
  rw [he, coeffRead_state S (Nat.add_lt_add_right (letIdx_lt _) 1), coeffStateSlot_letter]
  rfl

private theorem coeffPointSquareEnt_eq (a b : Fin d) (l : ℕ) (hl : l < 2 * g + 1)
    (i j : Fin (s * d)) :
    coeffPointSquareEntS F z (sysCode F z S) (subCode F z h d Y) s g h d l i j =
      F.enc z (coeffStateSlot (coeffPointInverseBlockLin S Y a b) l i j) := by
  let p : Fin s × Fin d := finProdFinEquiv.symm i
  let q : Fin s × Fin d := finProdFinEquiv.symm j
  have hRead := coeffRead_state S (show l < 2 * (g + h) + 1 by omega) p.1 q.1
  unfold coeffPointSquareEntS
  change (if l = 0 then F.addC z
      (if p.2.val = q.2.val then sysReadS F z (sysCode F z S) s 1 1 l p.1 q.1 else F.zero z)
      (F.sumC z (fun f => F.mul z
        (sysReadS F z (sysCode F z S) s 1 1 (2 * (g + f) + 1) p.1 q.1)
        (ryS F z (subCode F z h d Y) d f p.2 q.2)) h)
    else if p.2.val = q.2.val then sysReadS F z (sysCode F z S) s 1 1 l p.1 q.1 else F.zero z) = _
  rw [hRead, F.zero_eq, ← apply_ite (F.enc z)]
  simp only [← Fin.ext_iff]
  by_cases h0 : l = 0
  · subst l
    rw [ite_eq_left rfl, coeffStateSlot_zero, coeffStateSlot_zero]
    let term (f : ℕ) : F.K z := if hf : f < h then
      coeffPathLastMatrix S ⟨f, hf⟩ p.1 q.1 * Y ⟨f, hf⟩ p.2 q.2 else 0
    have hSum : F.sumC z (fun f => F.mul z
        (sysReadS F z (sysCode F z S) s 1 1 (2 * (g + f) + 1) p.1 q.1)
        (ryS F z (subCode F z h d Y) d f p.2 q.2)) h =
        F.enc z (∑ f : Fin h, coeffPathLastMatrix S f p.1 q.1 * Y f p.2 q.2) := by
      rw [F.sumC_enc z (h := term) (fun f hf => by
        have ht : term f =
            coeffPathLastMatrix S ⟨f, hf⟩ p.1 q.1 * Y ⟨f, hf⟩ p.2 q.2 := by
          simp only [term, dite_eq_left hf]
        rw [coeffPointLastRead S ⟨f, hf⟩ p.1 q.1, ryS_subCode Y hf p.2.isLt q.2.isLt, yAt,
          dite_eq_left ⟨hf, p.2.isLt, q.2.isLt⟩, F.mul_enc, ht])]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun f _ => dite_eq_left f.isLt
    rw [hSum, F.addC_enc]
    rfl
  · have hl' : l - 1 < 2 * g := by omega
    have hl'' : l - 1 < 2 * (g + h) := by omega
    rw [ite_eq_right h0, coeffStateSlot, coeffStateSlot, ite_eq_right h0, ite_eq_right h0,
      dite_eq_left hl', dite_eq_left hl'']
    rfl

private theorem coeffPointInverseEnt_eq (a b : Fin d) {l i j : ℕ}
    (hl : l < 2 * g + 1) (hi : i < s * d + s) (hj : j < s * d + s) :
    coeffPointInverseEntS F z (sysCode F z S) (subCode F z h d Y) s g h d a b l i j =
      F.enc z (bordAt F z (coeffPointInverseBlockLin S Y a b) l i j) := by
  unfold coeffPointInverseEntS
  by_cases hi' : i < s * d <;> by_cases hj' : j < s * d
  · rw [ite_eq_left hi', ite_eq_left hj',
      coeffBordAt_state _ l ⟨i, hi'⟩ ⟨j, hj'⟩]
    exact coeffPointSquareEnt_eq S Y a b l hl ⟨i, hi'⟩ ⟨j, hj'⟩
  · let p : Fin (s * d) := ⟨i, hi'⟩
    let q : Fin s := ⟨j - s * d, by omega⟩
    have he : s * d + q.val = j := by dsimp [q]; omega
    rw [ite_eq_left hi', ite_eq_right hj', ← he, coeffBordAt_input _ l p q]
    let I : Fin s × Fin d := finProdFinEquiv.symm p
    change (if l = 0 ∧ I.1.val = (s * d + q.val) - s * d ∧ I.2.val = b.val then
        F.negC z (F.one z) else F.zero z) =
      F.enc z (if l = 0 then -(if I.1 = q ∧ I.2 = b then 1 else 0) else 0)
    simp only [Nat.add_sub_cancel_left, ← Fin.ext_iff, F.one_eq, F.negC_enc, F.zero_eq]
    split_ifs <;> simp_all
  · let p : Fin s := ⟨i - s * d, by omega⟩
    let q : Fin (s * d) := ⟨j, hj'⟩
    have he : s * d + p.val = i := by dsimp [p]; omega
    rw [ite_eq_right hi', ← he, coeffBordAt_output _ l p q]
    let J : Fin s × Fin d := finProdFinEquiv.symm q
    change (if j < s * d ∧ l = 0 ∧ (s * d + p.val) - s * d = J.1.val ∧ J.2.val = a.val then
        F.one z else F.zero z) =
      F.enc z (if l = 0 then (if p = J.1 ∧ J.2 = a then 1 else 0) else 0)
    simp only [hj', true_and, Nat.add_sub_cancel_left, ← Fin.ext_iff, F.one_eq, F.zero_eq]
    split_ifs <;> simp_all
  · let p : Fin s := ⟨i - s * d, by omega⟩
    let q : Fin s := ⟨j - s * d, by omega⟩
    have he₁ : s * d + p.val = i := by dsimp [p]; omega
    have he₂ : s * d + q.val = j := by dsimp [q]; omega
    rw [ite_eq_right hi', ite_eq_right (fun hc => hj' hc.1), ← he₁, ← he₂, coeffBordAt_corner,
      F.zero_eq]

/-- Every coded inverse copy block is exactly the system with those selected ports. -/
theorem coeffPointInverseBlockS_eq (a b : Fin d) :
    coeffPointInverseBlockS F z (sysCode F z S) (subCode F z h d Y) s g h d a b =
      sysCode F z (coeffPointInverseBlockLin S Y a b) :=
  coeffEncodeBorders _ _ fun _ hl _ hi _ hj => coeffPointInverseEnt_eq S Y a b hl hi hj

end Counting
