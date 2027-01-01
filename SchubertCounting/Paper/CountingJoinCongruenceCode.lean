module

public import SchubertCounting.FPLinearAlgebra.ExtCodeArith
public import SchubertCounting.FPLinearAlgebra.ExtCodeOverEnc

/-! # Coded solution and readback for a coefficient congruence -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra Finset LinearProgramming Matrix

/-- Extract the code of one right-hand column in row-major format. -/
def congruenceColumnS (F : FieldCode) (z B : List Bool) (m k j : ℕ) : List Bool :=
  (List.range m).flatMap fun i => F.ent z B k i j

/-- Use the coded Gauss–Jordan solver on one right-hand column. -/
def congruenceSolutionS (F : FieldCode) (z A B : List Bool) (m n k j : ℕ) : List Bool :=
  (F.solveS z m n A (congruenceColumnS F z B m k j)).drop 1

/-- Solve the congruence by columns and multiply by the readback matrix. -/
def congruenceReadS (F : FieldCode) (z A B C : List Bool) (m n p k : ℕ) : List Bool :=
  (List.range (p * k)).flatMap fun t =>
    let X := congruenceSolutionS F z A B m n k (t % k)
    F.sumC z (fun i => F.mul z (F.ent z C n (t / k) i) (F.blk z X i)) n

section Complexity

variable {F : FieldCode} {Z A B C : List Bool → List Bool}
  {M N P K J : List Bool → ℕ}

private theorem congruenceColumnS_FP (hZ : Z ∈ FP) (hB : B ∈ FP)
    (hM : UnaryFn M) (hK : UnaryFn K) (hJ : UnaryFn J) :
    (fun q => congruenceColumnS F (Z q) (B q) (M q) (K q) (J q)) ∈ FP := by
  exact flatMap_range_mem_FP' hM
    (F.ent_FP (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hB)
      hK.lift UnaryFn.idx hJ.lift)

private theorem congruenceSolutionS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hB : B ∈ FP)
    (hM : UnaryFn M) (hN : UnaryFn N) (hK : UnaryFn K) (hJ : UnaryFn J) :
    (fun q => congruenceSolutionS F (Z q) (A q) (B q) (M q) (N q) (K q) (J q)) ∈ FP := by
  exact drop_mem_FP (F.solveS_FP hZ hA (congruenceColumnS_FP (F := F) hZ hB hM hK hJ) hM hN)
    (UnaryFn.const 1)

/-- The solve and readback use polynomial time for unary sizes and polynomial-time input codes. -/
theorem congruenceReadS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hB : B ∈ FP) (hC : C ∈ FP)
    (hM : UnaryFn M) (hN : UnaryFn N) (hP : UnaryFn P) (hK : UnaryFn K) :
    (fun q => congruenceReadS F (Z q) (A q) (B q) (C q) (M q) (N q) (P q) (K q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have ha := mem_FP_comp pairFst_mem_FP hA
  have hb := mem_FP_comp pairFst_mem_FP hB
  have hr := UnaryFn.idx.div hK.lift
  have hj := UnaryFn.idx.mod hK.lift
  have hS := congruenceSolutionS_FP (F := F) hz ha hb hM.lift hN.lift hK.lift hj
  refine flatMap_range_mem_FP' (hP.mul hK) (F.sumC_FP hz hN.lift ?_)
  have hzz := mem_FP_comp pairFst_mem_FP hz
  have hcc : (fun q => C (pairFst (pairFst q))) ∈ FP := mem_FP_comp ctx₂_mem_FP hC
  have hSS := mem_FP_comp pairFst_mem_FP hS
  have hEntry := F.ent_FP hzz hcc hN.lift.lift hr.lift UnaryFn.idx
  have hSolEntry := F.blk_FP hzz hSS UnaryFn.idx
  exact F.mul_FP hzz hEntry hSolEntry

end Complexity

section Correctness

variable {F : FieldCode} {z : List Bool} {m n p k : ℕ}

/-- Extracting a column from an ordinary matrix code produces its ordinary vector code. -/
theorem congruenceColumnS_enc (B : ℕ → ℕ → F.K z) {j : ℕ} (hj : j < k) :
    congruenceColumnS F z (F.matEnc z B m k) m k j = F.vecEnc z (fun i => B i j) m := by
  unfold congruenceColumnS FieldCode.vecEnc
  exact List.flatMap_congr fun i hi => FieldCode.ent_matEnc (List.mem_range.mp hi) hj

/-- The coded column procedure outputs a solution whenever the system is consistent. -/
theorem congruenceSolutionS_enc (A B : ℕ → ℕ → F.K z) {j : ℕ} (hj : j < k)
    (h : ∃ x, Solves A m n x (fun i => B i j)) :
    ∃ x, Solves A m n x (fun i => B i j) ∧
      congruenceSolutionS F z (F.matEnc z A m n) (F.matEnc z B m k) m n k j =
        F.vecEnc z x n := by
  let y := fun i => B i j
  let R := gjRun m (n + 1) (augMat A y n)
  let r := rowStart R m (n + 1)
  have hfree : pivAt R (n + 1) r n = r := by
    by_contra hPiv
    obtain ⟨x, hx⟩ := h
    exact not_solves_of_piv m n A y hPiv x hx
  refine ⟨solveVec R n r, solves_of_free m n A y hfree, ?_⟩
  rw [congruenceSolutionS, congruenceColumnS_enc B hj, FieldCode.solveS_enc]
  rfl

/-- Any proved solution-independent readback is the matrix returned by the coded
column solver, including when the congruence matrix is singular. -/
theorem congruenceReadS_enc (A B C Z : ℕ → ℕ → F.K z)
    (h : ∀ j < k, ∃ x, Solves A m n x (fun i => B i j))
    (hOut : ∀ j < k, ∀ x, Solves A m n x (fun i => B i j) →
      ∀ i < p, ∑ l ∈ range n, C i l * x l = Z i j) :
    congruenceReadS F z (F.matEnc z A m n) (F.matEnc z B m k) (F.matEnc z C p n) m n p k =
      F.matEnc z Z p k := by
  unfold congruenceReadS
  conv_rhs => rw [FieldCode.matEnc]
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have hk : 0 < k := by
    by_contra hn
    have : k = 0 := by omega
    simp [this] at ht'
  have hi : t / k < p := (Nat.div_lt_iff_lt_mul hk).mpr ht'
  have hj : t % k < k := Nat.mod_lt _ hk
  obtain ⟨x, hx, he⟩ := congruenceSolutionS_enc A B hj (h (t % k) hj)
  rw [he, ← hOut (t % k) hj x hx (t / k) hi]
  exact F.sumC_enc z fun l hl => by
    rw [FieldCode.ent_matEnc hi hl, F.blk_vecEnc x hl, F.mul_enc]

end Correctness

end Counting.FixedJoin
