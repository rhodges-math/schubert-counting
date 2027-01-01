module

public import SchubertCounting.Paper.CountingFoldedConjugateCode
public import SchubertCounting.Paper.CountingFoldedDehomogenize
public import SchubertCounting.Paper.CountingFPNormRankCode

/-! # Coded dehomogenization of the fixed affine tuple -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming FPLinearAlgebra Matrix

variable (F : FieldCode)

/-- The row-major code of the first matrix `Y_0` of a coded substitution of size `n`. -/
def foldedFirstCode (z H : List Bool) (n : ℕ) : List Bool :=
  foldedMatrixCode n n fun i j => FPNormRank.ryS F z H n 0 i j

private theorem foldedFirstCode_FP {Z H : List Bool → List Bool} {N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hH : H ∈ FP) (hN : UnaryFn N) :
    (fun q => foldedFirstCode F (Z q) (H q) (N q)) ∈ FP := by
  unfold foldedFirstCode
  refine foldedMatrixCode_FP hN hN ?_
  intro C I J hC hI hJ
  exact FPNormRank.ryS_FP (mem_FP_comp hC hZ) (mem_FP_comp hC hH) (hN.comp hC)
    (UnaryFn.const 0) hI hJ

/-- One entry after right division by the homogenizing matrix. -/
def foldedDehomEntryCode (z H : List Bool) (n f i j : ℕ) : List Bool :=
  CanonFP.matMulAtS F z n (FPNormRank.ryS F z H n (f + 1))
    (foldedInverseEntryCode F z (foldedFirstCode F z H n) n) i j

/-- Row-major code of the full affine tuple. -/
def foldedDehomCode (z H : List Bool) (l n : ℕ) : List Bool :=
  (List.range (l * (n * n))).flatMap fun i =>
    foldedDehomEntryCode F z H n (i / (n * n)) (i % (n * n) / n) (i % (n * n) % n)

private theorem foldedFirstCode_enc {z : List Bool} {n l : ℕ}
    (Y : Fin (l + 1) → Matrix (Fin n) (Fin n) (F.K z)) :
    foldedFirstCode F z (FPNormRank.subCode F z (l + 1) n Y) n =
      F.matEnc z (CanonFP.padRect (Y 0)) n n := by
  apply foldedMatrixCode_enc
  intro i j
  rw [FPNormRank.ryS_subCode Y (Nat.succ_pos l) i.isLt j.isLt]
  exact congrArg (F.enc z) (dite_eq_left ⟨Nat.succ_pos l, i.isLt, j.isLt⟩)

private theorem foldedDehomEntryCode_enc {z : List Bool} {n l : ℕ}
    (Y : Fin (l + 1) → Matrix (Fin n) (Fin n) (F.K z)) (hY : IsUnit (Y 0))
    (f : Fin l) (i j : Fin n) :
    foldedDehomEntryCode F z (FPNormRank.subCode F z (l + 1) n Y) n f.val i.val j.val =
      F.enc z ((Y f.succ * Ring.inverse (Y 0)) i j) := by
  apply CanonFP.matMulAtS_enc (Y f.succ) (Ring.inverse (Y 0))
  · intro k
    have hf : f.val + 1 < l + 1 := Nat.succ_lt_succ f.isLt
    rw [FPNormRank.ryS_subCode Y hf i.isLt k.isLt]
    exact congrArg (F.enc z) (dite_eq_left ⟨hf, i.isLt, k.isLt⟩)
  · intro k
    rw [foldedFirstCode_enc F Y]
    exact foldedInverseEntryCode_enc F (Y 0) hY k j

/-- The coded dehomogenization agrees with the affine tensor substitution. -/
theorem foldedDehomCode_enc {z : List Bool} {n l : ℕ}
    (Y : Fin (l + 1) → Matrix (Fin n) (Fin n) (F.K z)) (hY : IsUnit (Y 0)) :
    foldedDehomCode F z (FPNormRank.subCode F z (l + 1) n Y) l n =
      FPNormRank.subCode F z l n (fun i => Y i.succ * Ring.inverse (Y 0)) := by
  unfold foldedDehomCode FPNormRank.subCode
  refine List.flatMap_congr fun k hk => ?_
  have hk' := List.mem_range.mp hk
  have hf : k / (n * n) < l := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hk')
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by simp [he] at hk'
  have hi : k % (n * n) / n < n := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hn hn))
  have hj : k % (n * n) % n < n := Nat.mod_lt _ hn
  change foldedDehomEntryCode F z (FPNormRank.subCode F z (l + 1) n Y) n
    (k / (n * n)) (k % (n * n) / n) (k % (n * n) % n) = _
  have he := foldedDehomEntryCode_enc F Y hY ⟨_, hf⟩ ⟨_, hi⟩ ⟨_, hj⟩
  rw [FPNormRank.yAt, dite_eq_left ⟨hf, hi, hj⟩]
  exact he

private theorem foldedDehomEntryCode_FP {Z H : List Bool → List Bool} {N Li I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hH : H ∈ FP) (hN : UnaryFn N) (hL : UnaryFn Li)
    (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => foldedDehomEntryCode F (Z q) (H q) (N q) (Li q) (I q) (J q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hH' := mem_FP_comp pairFst_mem_FP hH
  have hFirst := foldedFirstCode_FP F hZ hH hN
  have hA := FPNormRank.ryS_FP (F := F) hZ' hH' hN.lift (hL.lift.add (UnaryFn.const 1))
    hI.lift UnaryFn.idx
  have hB := foldedInverseEntryCode_FP F hZ' (mem_FP_comp pairFst_mem_FP hFirst) hN.lift
    UnaryFn.idx hJ.lift
  exact F.sumC_FP hZ hN (F.mul_FP hZ' hA hB)

/-- Dehomogenizing the full tuple takes polynomial bit time. -/
theorem foldedDehomCode_FP {Z H : List Bool → List Bool} {L N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hH : H ∈ FP) (hL : UnaryFn L) (hN : UnaryFn N) :
    (fun q => foldedDehomCode F (Z q) (H q) (L q) (N q)) ∈ FP := by
  have hS := hN.mul hN
  exact flatMap_range_mem_FP' (hL.mul hS)
    (foldedDehomEntryCode_FP F (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hH)
      hN.lift (UnaryFn.idx.div hS.lift)
      ((UnaryFn.idx.mod hS.lift).div hN.lift) ((UnaryFn.idx.mod hS.lift).mod hN.lift))

end Counting
