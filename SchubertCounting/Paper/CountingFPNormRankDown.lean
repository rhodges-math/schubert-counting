module

public import SchubertCounting.Paper.CountingFPNormRankState
public import SchubertCounting.Paper.CountingRankNormAlgoStep

/-!
# Rounding and reducing the tensor size on codes

Above the target size, round and delete the last row and column. Once the size is at
most the target plus one, round at that size.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP

variable (F : FieldCode) (z : List Bool)

/-- A coded rounding routine, with polynomial-time context, arguments and substitution. -/
def NormRoundFP (R : List Bool → ℕ → List Bool → ℕ → List Bool) : Prop :=
  ∀ {X Ys : List Bool → List Bool} {H T : List Bool → ℕ},
    X ∈ FP → Ys ∈ FP → UnaryFn H → UnaryFn T → (fun q => R (X q) (H q) (Ys q) (T q)) ∈ FP

/-- Round and discard the last row and column of each substitution matrix. -/
def roundCornerS (R : ℕ → List Bool → ℕ → List Bool) (e U t : ℕ) (state : List Bool) :
    List Bool :=
  let h := subSizeS state
  let ys := subDataS F z e U h state
  packSubS F z e U (h - 1) (subCornerS F z (R h ys t) e h (h - 1))

/-- Coded rounding and size reduction. -/
def roundDownS (R : ℕ → List Bool → ℕ → List Bool) (e U t h : ℕ) (ys : List Bool) :
    List Bool :=
  let start := packSubS F z e U h ys
  if h = 0 then start else
    let state := loopN (fun _ => roundCornerS F z R e U t) (h - (t + 1)) start
    let k := subSizeS state
    packSubS F z e U k (R k (subDataS F z e U k state) t)

/-- Rounding down preserves the fixed length of the packed substitution state. -/
@[simp] theorem length_roundDownS (R : ℕ → List Bool → ℕ → List Bool) (e U t h : ℕ)
    (ys : List Bool) : (roundDownS F z R e U t h ys).length = stateLen F z e U := by
  dsimp only [roundDownS]
  split_ifs <;> exact length_packSubS _ _ _ _ _ _

/-- In a loop with a constant step function, apply the extra step to the seed. -/
theorem loopN_roundCorner_succ {S : Type*} (f : S → S) (k : ℕ) (s : S) :
    loopN (fun _ => f) (k + 1) s = loopN (fun _ => f) k (f s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

/-- Mathematical rounding agrees with a coded callback on all admissible calls. -/
def NormRoundRel {e n U : ℕ} {E : Type*} [DivisionRing E] [Algebra (F.K z) E]
    (C : Fin e → Matrix (Fin n) (Fin n) E) (B : NormRankOps (F.K z) (Fin e))
    (R : ℕ → List Bool → ℕ → List Bool) : Prop :=
  ∀ (h : ℕ) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) (t : ℕ), h ≤ U →
    0 < h → n * h < B.trials.length → (t - 1) * h < rightRank (tensMat C Y) →
    R h (subCode F z e h Y) t = subCode F z e h (B.round h Y t)

/-- The coded reduction computes the prescribed rounding and size reduction. -/
theorem roundDownS_eq {e n U : ℕ} {E : Type*} [DivisionRing E] [Algebra (F.K z) E]
    {C : Fin e → Matrix (Fin n) (Fin n) E} {B : NormRankOps (F.K z) (Fin e)} (hB : B.Spec C)
    {R : ℕ → List Bool → ℕ → List Bool} (hR : NormRoundRel F z (U := U) C B R)
    {t : ℕ} (ht : 1 ≤ t) :
    ∀ (h : ℕ) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)), h ≤ U →
      0 < h → n * h < B.trials.length → (t - 1) * h < rightRank (tensMat C Y) →
      let out := roundDown B t h Y
      roundDownS F z R e U t h (subCode F z e h Y) =
        packSubS F z e U out.1 (subCode F z e out.1 out.2) := by
  intro h
  induction h with
  | zero => intro _ _ h0; omega
  | succ h ih =>
    intro Y hU hpos hn hr
    let YR := B.round (h + 1) Y t
    have hround := hR (h + 1) Y t hU hpos hn hr
    dsimp only
    by_cases hs : h + 1 ≤ t + 1
    · have hsub : h + 1 - (t + 1) = 0 := Nat.sub_eq_zero_of_le hs
      rw [roundDown_succ_le Y hs, roundDownS, ite_eq_right (Nat.succ_ne_zero h), hsub, loopN_zero]
      dsimp only
      rw [subSizeS_pack F z e U (h + 1) _ hU, subDataS_pack F z hU Y, hround]
    · let Y' := fun i => (YR i).submatrix Fin.castSucc Fin.castSucc
      have hcor : roundCornerS F z R e U t (packSubS F z e U (h + 1) (subCode F z e (h + 1) Y)) =
          packSubS F z e U h (subCode F z e h Y') := by
        rw [roundCornerS]
        dsimp only
        rw [subSizeS_pack F z e U (h + 1) _ hU, subDataS_pack F z hU Y,
          hround, Nat.add_sub_cancel, subCornerS_eq F z (Nat.le_succ h) YR]
        rfl
      have hB' := hB.round_spec (h + 1) Y t hpos hn hr
      have hr' : (t - 1) * h < rightRank (tensMat C Y') := by
        rw [show Y' = (fun i => (YR i).submatrix Fin.castSucc Fin.castSucc) from rfl,
          tensMat_dropLast]
        exact rank_reduce _ hB' ht (by omega)
      have hn' := (Nat.mul_le_mul_left n (Nat.le_succ h)).trans_lt hn
      have hh : h ≠ 0 := by omega
      have hcount : h + 1 - (t + 1) = h - (t + 1) + 1 := by omega
      rw [roundDown_succ_gt Y hs, ← ih Y' (by omega) (Nat.pos_of_ne_zero hh) hn' hr']
      unfold roundDownS
      rw [ite_eq_right (Nat.succ_ne_zero h), ite_eq_right hh, hcount, loopN_roundCorner_succ, hcor]

variable {F z}

private theorem roundCornerS_FP {R : List Bool → ℕ → List Bool → ℕ → List Bool} (hR : NormRoundFP R)
    {X Z S : List Bool → List Bool} {E U T : List Bool → ℕ}
    (hX : X ∈ FP) (hZ : Z ∈ FP) (hS : S ∈ FP) (hE : UnaryFn E) (hU : UnaryFn U)
    (hT : UnaryFn T) :
    (fun q => roundCornerS F (Z q) (R (X q)) (E q) (U q) (T q) (S q)) ∈ FP := by
  have hh := subSizeS_unary hS
  have hk := hh.sub (UnaryFn.const 1)
  have hys := subDataS_FP (F := F) hZ hS hE hU hh
  exact packSubS_FP hZ (subCornerS_FP F hZ (hR hX hys hh hT) hE hh hk) hE hU hk

/-- Coded rounding and size reduction is polynomial-time. -/
theorem roundDownS_FP {R : List Bool → ℕ → List Bool → ℕ → List Bool} (hR : NormRoundFP R)
    {X Z Ys : List Bool → List Bool} {E U T H : List Bool → ℕ}
    (hX : X ∈ FP) (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hE : UnaryFn E) (hU : UnaryFn U)
    (hT : UnaryFn T) (hH : UnaryFn H) :
    (fun q => roundDownS F (Z q) (R (X q)) (E q) (U q) (T q) (H q) (Ys q)) ∈ FP := by
  have hstart := packSubS_FP (F := F) hZ hYs hE hU hH
  have hloop := loopN_mem_FP
    (step := fun q _ => roundCornerS F (Z q) (R (X q)) (E q) (U q) (T q))
    (roundCornerS_FP hR (mem_FP_comp ctx₂_mem_FP hX) (mem_FP_comp ctx₂_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (hE.comp ctx₂_mem_FP) (hU.comp ctx₂_mem_FP)
      (hT.comp ctx₂_mem_FP)) hstart (hH.sub (hT.add (UnaryFn.const 1))) (stateLen_unary hZ hE hU)
    (fun _ _ _ _ => length_packSubS _ _ _ _ _ _) (fun _ => length_packSubS _ _ _ _ _ _)
  have hk := subSizeS_unary hloop
  have hy := subDataS_FP (F := F) hZ hloop hE hU hk
  exact FPPred.ite_mem_FP (FPPred.eq hH (UnaryFn.const 0)) hstart
    (packSubS_FP hZ (hR hX hy hk hT) hE hU hk)

end FPNormRank

end Counting

