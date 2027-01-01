module

public import SchubertCounting.FPLinearAlgebra.GaussJordanOutFP

/-!
# Solving linear systems on codes in polynomial time

`FieldCode.solveS z m n sA sY` takes the code `sA` of an `m × n` matrix `A` and the code `sY`
of a vector `y` of length `m`, builds the code of the augmented matrix `[A | y]`
(`FieldCode.augS`), runs the elimination and returns one bit, `true` exactly when the system
`A x = y` has a solution, followed by the code of the vector `solveVec` of length `n`
(`FieldCode.solveS_enc`), which is a solution when the bit is `true`
(`FPLinearAlgebra.solves_of_free`, `FPLinearAlgebra.not_solves_of_piv`). It is polynomial-time
(`FieldCode.solveS_FP`).
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

namespace FieldCode

variable (F : FieldCode)

/-- The code of the augmented matrix `[A | y]` from the codes of `A` and `y`. -/
def augS (z : List Bool) (m n : ℕ) (sA sY : List Bool) : List Bool :=
  (List.range (m * (n + 1))).flatMap fun t => fitTo (F.w z)
    (if t % (n + 1) < n then F.ent z sA n (t / (n + 1)) (t % (n + 1))
      else blockOf (F.w z) sY (t / (n + 1)))

/-- The run on the augmented code. -/
def solRunS (z : List Bool) (m n : ℕ) (sA sY : List Bool) : List Bool :=
  F.gjRunS z m (n + 1) (F.augS z m n sA sY)

/-- The rank of the augmented code. -/
def solRankS (z : List Bool) (m n : ℕ) (sA sY : List Bool) : ℕ :=
  F.rankS z m (n + 1) (F.augS z m n sA sY)

/-- Coordinate `b` of the solution on codes. -/
def solEntS (z : List Bool) (n : ℕ) (R : List Bool) (r b : ℕ) : List Bool :=
  fitTo (F.w z) (if F.pivAtS z R (n + 1) r b < r then F.ent z R (n + 1) (F.pivAtS z R (n + 1) r b) n
    else F.zero z)

/-- **Solving `A x = y` on codes**: the solvability bit, then the code of `solveVec`. -/
def solveS (z : List Bool) (m n : ℕ) (sA sY : List Bool) : List Bool :=
  [decide (F.pivAtS z (F.solRunS z m n sA sY) (n + 1) (F.solRankS z m n sA sY) n =
      F.solRankS z m n sA sY)] ++
    (List.range n).flatMap (F.solEntS z n (F.solRunS z m n sA sY) (F.solRankS z m n sA sY))

variable {F} {z : List Bool}

/-- The augmented code is the code of the augmented matrix. -/
theorem augS_enc (A : ℕ → ℕ → F.K z) (y : ℕ → F.K z) (m n : ℕ) :
    F.augS z m n (F.matEnc z A m n) (F.vecEnc z y m) = F.matEnc z (augMat A y n) m (n + 1) := by
  unfold augS
  conv_rhs => rw [matEnc]
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have ha : t / (n + 1) < m := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr ht'
  unfold augMat
  split_ifs with h
  · rw [ent_matEnc ha h, fitTo_of_length (F.length_enc _ _)]
  · rw [F.blockOf_vecEnc z y ha, fitTo_of_length (F.length_enc _ _)]

/-- **What `solveS` returns** on codes of `A` and `y`. -/
theorem solveS_enc (A : ℕ → ℕ → F.K z) (y : ℕ → F.K z) (m n : ℕ) :
    F.solveS z m n (F.matEnc z A m n) (F.vecEnc z y m) =
      [decide (pivAt (gjRun m (n + 1) (augMat A y n)) (n + 1)
        (rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1)) n =
          rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1))] ++
      F.vecEnc z (solveVec (gjRun m (n + 1) (augMat A y n)) n
        (rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1))) n := by
  have hr : rowStart (gjRun m (n + 1) (augMat A y n)) m (n + 1) ≤ m := firstIdx_le
  unfold solveS solRunS solRankS
  rw [augS_enc, rankS, gjRunS_matEnc, rowStartS_matEnc le_rfl, pivAtS_matEnc hr]
  congr 1
  unfold vecEnc
  refine List.flatMap_congr fun b hb => ?_
  unfold solveVec solEntS
  rw [pivAtS_matEnc hr]
  split_ifs with h
  · rw [ent_matEnc (by omega) (Nat.lt_succ_self n), fitTo_of_length (F.length_enc _ _)]
  · rw [F.zero_eq, fitTo_of_length (F.length_enc _ _)]

/-- **Solving on codes is polynomial-time.** -/
theorem solveS_FP {Z SA SY : List Bool → List Bool} {Mm N : List Bool → ℕ} (hZ : Z ∈ FP)
    (hA : SA ∈ FP) (hY : SY ∈ FP) (hM : UnaryFn Mm) (hN : UnaryFn N) :
    (fun q => F.solveS (Z q) (Mm q) (N q) (SA q) (SY q)) ∈ FP := by
  have hN1 : UnaryFn fun q => N q + 1 := hN.add (UnaryFn.const 1)
  have hw := F.w_unary.comp hZ
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hN1' := hN1.comp pairFst_mem_FP
  have haug : (fun q => F.augS (Z q) (Mm q) (N q) (SA q) (SY q)) ∈ FP := by
    refine flatMap_range_mem_FP' (hM.mul hN1) (fitTo_mem_FP (F.w_unary.comp h1)
      (FPPred.ite_mem_FP (FPPred.lt (UnaryFn.idx.mod hN1') (hN.comp pairFst_mem_FP))
        (F.ent_FP h1 (mem_FP_comp pairFst_mem_FP hA) (hN.comp pairFst_mem_FP)
          (UnaryFn.idx.div hN1') (UnaryFn.idx.mod hN1'))
        (blockOf_mem_FP (F.w_unary.comp h1) (mem_FP_comp pairFst_mem_FP hY)
          (UnaryFn.idx.div hN1'))))
  have hlen : ∀ q, (F.augS (Z q) (Mm q) (N q) (SA q) (SY q)).length =
      Mm q * (N q + 1) * F.w (Z q) := fun q =>
    length_flatMap_range_const _ _ _ fun _ => length_fitTo _ _
  have hR : (fun q => F.solRunS (Z q) (Mm q) (N q) (SA q) (SY q)) ∈ FP :=
    F.gjRunS_FP hZ haug hM hN1 hlen
  have hr : UnaryFn fun q => F.solRankS (Z q) (Mm q) (N q) (SA q) (SY q) :=
    F.rankS_unary hZ haug hM hN1 hlen
  have hflag := (FPPred.eq (F.pivAtS_unary hZ hR hN1 hr hN) hr).flag_mem_FP
  have hR' := mem_FP_comp pairFst_mem_FP hR
  have hr' := hr.comp pairFst_mem_FP
  have hpb := F.pivAtS_unary h1 hR' hN1' hr' UnaryFn.idx
  have hvec : (fun q => (List.range (N q)).flatMap (F.solEntS (Z q) (N q)
      (F.solRunS (Z q) (Mm q) (N q) (SA q) (SY q)) (F.solRankS (Z q) (Mm q) (N q) (SA q) (SY q))))
      ∈ FP :=
    flatMap_range_mem_FP' hN (fitTo_mem_FP (F.w_unary.comp h1)
      (FPPred.ite_mem_FP (FPPred.lt hpb hr') (F.ent_FP h1 hR' hN1' hpb (hN.comp pairFst_mem_FP))
        (mem_FP_comp h1 F.zero_FP)))
  exact Cobham.appendFn_mem_FP hflag hvec

end FieldCode

end FPLinearAlgebra
