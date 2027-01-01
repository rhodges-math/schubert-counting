module

public import SchubertCounting.Paper.CountingFixedJoinDetCorrect
public import SchubertCounting.Paper.CountingFixedJoinWitnessCompression

/-! # The rank gap for the active pencil over the passive coefficient division ring -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D : Type} [Field E] [DecidableEq E] [DivisionRing D] [Algebra E D]
  {ι κ : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [DecidableEq κ] {s hX hY bound : ℕ}

/-- A singular active pencil of size \(j+1\) has rank at most \(j h\) after a central
substitution of size \(h\). The Laurent coefficients remain in the coefficient division ring. -/
theorem letterTensorLaur_rank_gap {j h : ℕ}
    (L : Option ι → Matrix (Fin (j + 1)) (Fin (j + 1)) (Laur D))
    (X : Option ι → Matrix (Fin h) (Fin h) D)
    (hX : ∀ l p q d, Commute (X l p q) d) (hL : ¬ IsUnit (letterPencilLaur L)) :
    rightRank (letterTensorLaur (RingHom.id D) L X) ≤ j * h := by
  have hRank := letterTensor_rank_le
    ((LetterCoefficients.costSeries (0 : ι → ℤ)).outer (H := Multiplicative ℤ))
    (mapL (RingHom.id D)) L (fun l => (X l).map MNSeries.C) (fun l p q f => by
      change Commute (MNSeries.C (X l p q)) (mapL (RingHom.id D) f)
      apply laur_ext
      intro a
      rw [coeffL_C_mul, coeffL_mul_C, coeffL_mapL, RingHom.id_apply]
      exact (hX l p q (coeffL f a)).eq)
  change rightRank (letterTensorLaur (RingHom.id D) L X) ≤
    rightRank (letterPencilLaur L) * h at hRank
  have hsmall : rightRank (letterPencilLaur L) ≤ j := by
    have hn : rightNullity (letterPencilLaur L) ≠ 0 :=
      fun hz => hL ((isUnit_iff_rightNullity_eq_zero _).mpr hz)
    have he := rightRank_add_rightNullity (letterPencilLaur L)
    rw [Fintype.card_fin] at he
    omega
  exact hRank.trans (Nat.mul_le_mul_right h hsmall)

/-- Once the base tests agree with the active pencil over the passive coefficient ring,
the fixed active tuple supplies the block matrix and the shrinking-space rank gap
for every step of the prefix search. -/
theorem productPrefixSearchSpec_of_fullness
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (L : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (hActive : PreservesFullness (RingHom.id D)
      (fun l => (optLetter TX l).map (algebraMap E D)) bound)
    (hs : s ≤ bound)
    (hTest : ∀ {j} (pre : OrderPrefix s j),
      Function.Injective pre.row → Function.Injective pre.col →
      (productBaseFull (pre.coefficients C) TX TY eX eY = true ↔
        IsUnit ((letterPencilLaur L).submatrix pre.row pre.col)))
    (hBase : productBaseFull C TX TY eX eY = true) :
    ProductPrefixSearchSpec C TX TY eX eY := by
  let X : Option ι → Matrix (Fin hX) (Fin hX) D := fun l => (optLetter TX l).map (algebraMap E D)
  let B := letterTensorLaur (RingHom.id D) L X
  have hCentral (l : Option ι) (a b : Fin hX) (d : D) : Commute (X l a b) d :=
    Algebra.commutes (optLetter TX l a b) d
  have hPre {j} (pre : OrderPrefix s j) (hr : Function.Injective pre.row)
      (hc : Function.Injective pre.col)
      (hp : productBaseFull (pre.coefficients C) TX TY eX eY = true) :
      IsUnit (pre.blocks B) := by
    have hj : Fintype.card (Fin j) ≤ bound := by
      simpa using (Fintype.card_le_of_injective pre.row hr).trans
        (show Fintype.card (Fin s) ≤ bound by simpa)
    exact isUnit_letterTensorLaur_of_fullness (RingHom.id D) X hCentral hActive hj
      (fun l => (L l).submatrix pre.row pre.col) ((hTest pre hr hc).mp hp)
  let whole : OrderPrefix s s := ⟨id, id⟩
  have hB : IsUnit B := hPre whole Function.injective_id Function.injective_id hBase
  let _ : Nonempty (Fin hX) := ⟨eX⟩
  apply productPrefixSearchSpec_of_rankGap C TX TY eX eY B hB hPre
  intro j pre hr hc hf
  have hn : ¬ IsUnit (letterPencilLaur (fun l => (L l).submatrix pre.row pre.col)) := by
    intro h
    exact Bool.false_ne_true (hf.symm.trans ((hTest pre hr hc).mpr h))
  change rightRank (letterTensorLaur (RingHom.id D)
    (fun l => (L l).submatrix pre.row pre.col) X) ≤ j * Fintype.card (Fin hX)
  simpa only [Fintype.card_fin] using
    letterTensorLaur_rank_gap (fun l => (L l).submatrix pre.row pre.col) X hCentral hn

end Counting.FixedJoin
