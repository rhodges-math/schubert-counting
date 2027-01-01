module

public import SchubertCounting.Paper.CountingFPCanonMatrix
public import SchubertCounting.FPLinearAlgebra.ExtCodeOverStr

/-! # Coded matrix inversion for the two fixed-tuple normalizations -/

@[expose] public section

namespace Counting

open Complexity LinearProgramming FPLinearAlgebra Matrix

variable (F : FieldCode)

/-- The row-major matrix code assembled from its entry codes. -/
def foldedMatrixCode (m n : ℕ) (A : ℕ → ℕ → List Bool) : List Bool :=
  (List.range (m * n)).flatMap fun i => A (i / n) (i % n)

/-- Row-major assembly preserves the input field codes. -/
theorem foldedMatrixCode_enc {z : List Bool} {m n : ℕ} (A : Matrix (Fin m) (Fin n) (F.K z))
    (X : ℕ → ℕ → List Bool) (hX : ∀ (i : Fin m) (j : Fin n), X i j = F.enc z (A i j)) :
    foldedMatrixCode m n X = F.matEnc z (CanonFP.padRect A) m n := by
  unfold foldedMatrixCode FieldCode.matEnc
  refine List.flatMap_congr fun k hk => ?_
  have hk' : k < m * n := List.mem_range.mp hk
  have hi : k / n < m := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hk')
  have hj : k % n < n := Nat.mod_lt _ (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk')
  simpa [CanonFP.padRect, hi, hj] using hX ⟨k / n, hi⟩ ⟨k % n, hj⟩

/-- The row-major code of a polynomial-time entry function is polynomial-time. -/
theorem foldedMatrixCode_FP {M N : List Bool → ℕ} {A : List Bool → ℕ → ℕ → List Bool}
    (hM : UnaryFn M) (hN : UnaryFn N) (hA : CanonFP.EntriesFP A) :
    (fun q => foldedMatrixCode (M q) (N q) (A q)) ∈ FP :=
  flatMap_range_mem_FP' (hM.mul hN)
    (hA pairFst_mem_FP (UnaryFn.idx.div hN.lift) (UnaryFn.idx.mod hN.lift))

/-- Solve against one identity column and read the requested inverse entry. -/
def foldedInverseEntryCode (z A : List Bool) (n i j : ℕ) : List Bool :=
  F.blk z ((F.solveS z n n A
    ((List.range n).flatMap fun k => CanonFP.diagEntryS F z k j)).drop 1) i

private theorem foldedSolvedCode_eq {z : List Bool} {n : ℕ}
    (A : ℕ → ℕ → F.K z) (y x : ℕ → F.K z)
    (hA : IsUnit (Matrix.of fun (i j : Fin n) => A i j)) (hx : Solves A n n x y) :
    (F.solveS z n n (F.matEnc z A n n) (F.vecEnc z y n)).drop 1 = F.vecEnc z x n := by
  let W := gjRun n (n + 1) (augMat A y n)
  let d := rowStart W n (n + 1)
  let xc := solveVec W n d
  have hfree : pivAt W (n + 1) d n = d := by
    by_contra hn
    exact not_solves_of_piv (A := A) (y := y) n n hn x hx
  have hc : Solves A n n xc y := solves_of_free (A := A) (y := y) n n hfree
  let M := Matrix.of fun (i j : Fin n) => A i j
  have heq (p : ℕ → F.K z) (hp : Solves A n n p y) :
      M *ᵥ (fun i : Fin n => p i) = fun i : Fin n => y i := by
    funext i
    change ∑ j : Fin n, A i j * p j = y i
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => A i j * p j) n]
    exact hp i i.isLt
  have he := (SkewFields.isUnit_iff_mulVec_eq_zero M).mp hA
    ((fun i : Fin n => xc i) - (fun i : Fin n => x i))
    (by rw [mulVec_sub, heq xc hc, heq x hx, sub_self])
  rw [F.solveS_enc]
  change F.vecEnc z xc n = _
  unfold FieldCode.vecEnc
  refine List.flatMap_congr fun i hi => ?_
  have hv := congrFun (sub_eq_zero.mp he) (⟨i, List.mem_range.mp hi⟩ : Fin n)
  rw [show xc i = x i from hv]

/-- The inverse entry returned by the solve equals the inverse matrix entry. -/
theorem foldedInverseEntryCode_enc {z : List Bool} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (F.K z)) (hA : IsUnit A) (i j : Fin n) :
    foldedInverseEntryCode F z (F.matEnc z (CanonFP.padRect A) n n) n i j =
      F.enc z (Ring.inverse A i j) := by
  let x (k : ℕ) := if hk : k < n then Ring.inverse A ⟨k, hk⟩ j else 0
  let y (k : ℕ) := if k = j.val then (1 : F.K z) else 0
  have he : Matrix.of (fun (p q : Fin n) => CanonFP.padRect A p q) = A := by
    refine Matrix.ext fun p q => ?_
    simp [CanonFP.padRect]
  have hy : (List.range n).flatMap (fun k => CanonFP.diagEntryS F z k j) = F.vecEnc z y n := by
    unfold FieldCode.vecEnc
    refine List.flatMap_congr fun k _ => ?_
    by_cases hk : k = j.val <;> simp [CanonFP.diagEntryS, y, hk, F.one_eq, F.zero_eq]
  have hx : Solves (CanonFP.padRect A) n n x y := by
    intro k hk
    rw [← Fin.sum_univ_eq_sum_range]
    have hp := congrFun (congrFun (Ring.mul_inverse_cancel A hA) ⟨k, hk⟩) j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at hp
    simpa [CanonFP.padRect, hk, Fin.isLt, x, y] using hp
  rw [foldedInverseEntryCode, hy, foldedSolvedCode_eq F _ _ _ (he.symm ▸ hA) hx]
  change blockOf (F.w z) (F.vecEnc z x n) i.val = F.enc z (Ring.inverse A i j)
  rw [F.blockOf_vecEnc z x i.isLt]
  simp [x, i.isLt]

/-- The inverse entry code is a polynomial-time computation. -/
theorem foldedInverseEntryCode_FP {Z A : List Bool → List Bool} {N I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : A ∈ FP) (hN : UnaryFn N) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => foldedInverseEntryCode F (Z q) (A q) (N q) (I q) (J q)) ∈ FP := by
  have hRhs : (fun q => (List.range (N q)).flatMap (fun k => CanonFP.diagEntryS F (Z q) k (J q)))
      ∈ FP := flatMap_range_mem_FP' hN
    (CanonFP.diagEntryS_FP (F := F) (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.idx hJ.lift)
  exact F.blk_FP hZ (drop_mem_FP (F.solveS_FP hZ hA hRhs hN hN) (UnaryFn.const 1)) hI

end Counting
