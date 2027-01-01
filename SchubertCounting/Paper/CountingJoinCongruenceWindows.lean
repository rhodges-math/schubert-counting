module

public import SchubertCounting.Paper.CountingFixedJoinAssembly
public import SchubertCounting.Paper.CountingJoinCongruence

/-! # Coefficient windows for the fixed-join update -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Windows

variable {D : Type} {m n : Type*} {N : ℕ}

/-- Shift a coefficient window by a nonnegative power of the uniformizer. -/
def shiftWindow [Zero D] (d : ℕ) (S : Matrix (m × Fin N) n D) : Matrix (m × Fin N) n D :=
  Matrix.of fun i j => if _hd : d ≤ i.2.val then
    S (i.1, ⟨i.2.val - d, (Nat.sub_le _ _).trans_lt i.2.isLt⟩) j else 0

/-- Shifting a window agrees with scaling the integral Laurent matrix before truncation. -/
theorem shiftWindow_eq [DivisionRing D] (d : ℕ) (A : Matrix m n (Laur D)) (hA : IsIntMat A) :
    shiftWindow d (truncColumns N A) = truncColumns N (piScale d A) := by
  refine Matrix.ext fun i j => ?_
  change (if _hd : d ≤ i.2.val then
    coeffL (A i.1 j) (↑(i.2.val - d) : ℤ) else 0) =
    coeffL (piPow d * A i.1 j) i.2
  rw [coeffL_piPow_mul]
  split_ifs with hd
  · rw [Int.ofNat_sub hd]
  · exact (hA i.1 j _ (by omega)).symm

/-- Expand a coefficient window to its truncated convolution matrix. -/
def convolutionWindow [Zero D] (S : Matrix (m × Fin N) n D) : Matrix (m × Fin N) (n × Fin N) D :=
  Matrix.of fun i j => if _hd : j.2.val ≤ i.2.val then
    S (i.1, ⟨i.2.val - j.2.val, (Nat.sub_le _ _).trans_lt i.2.isLt⟩) j.1 else 0

/-- The convolution matrix can be built from just the nonnegative coefficient window. -/
theorem convolutionWindow_eq [DivisionRing D] (A : Matrix m n (Laur D)) :
    convolutionWindow (truncColumns N A) = truncMat N A := by
  refine Matrix.ext fun i j => ?_
  change (if _hd : j.2.val ≤ i.2.val then
    coeffL (A i.1 j.1) (↑(i.2.val - j.2.val) : ℤ) else 0) =
      if j.2.val ≤ i.2.val then coeffL (A i.1 j.1) ((i.2 : ℤ) - j.2) else 0
  split_ifs with hd
  · rw [Int.ofNat_sub hd]
  · rfl

end Windows

section Readback

variable {D : Type} {ι α β : Type*} [DecidableEq α] {N : ℕ}

/-- Read the contracted coefficient windows from the truncated base and join values. -/
def contractedWindow [Ring D] (base : Matrix (α × Fin N) α D)
    (letters : ι → Matrix (α × Fin N) α D) (sim : Matrix (α × Fin N) α D)
    (e : α) : Option ι → Matrix (α × Fin N) α D
  | none => Matrix.of fun i j => sim i j + if i.1 = e then base (e, i.2) j else 0
  | some k => -letters k

/-- The readback commutes with taking the coefficient window of the stored tables. -/
theorem contractedWindow_eq [DivisionRing D] [Fintype α] (base : Matrix α α (Laur D))
    (letters : ι → Matrix α α (Laur D)) (sim : Matrix α α (Laur D)) (e : α) (k : Option ι) :
    contractedWindow (truncColumns N base) (fun i => truncColumns N (letters i))
      (truncColumns N sim) e k = truncColumns N (contractedCoeffs base letters sim e k) := by
  refine Matrix.ext fun ⟨i, d⟩ j => ?_
  cases k with
  | some k =>
    change -coeffL (letters k i j) d = coeffL (-letters k i j) d
    exact (coeffL_neg _ _).symm
  | none =>
    change coeffL (sim i j) d + (if i = e then coeffL (base e j) d else 0) =
      coeffL (sim i j + (Matrix.single e e (1 : Laur D) * base : Matrix α α (Laur D)) i j) d
    rw [coeffL_add]
    by_cases hi : i = e
    · subst i
      rw [ite_eq_left rfl, single_mul_apply_same, one_mul]
    · rw [ite_eq_right hi, single_mul_apply_of_ne (1 : Laur D) e e i j hi base, coeffL_zero]

variable [DecidableEq β]

/-- Repeat the selected base row in the evaluation copies. -/
def repeatBaseRowWindow [Zero D] (base : Matrix (α × Fin N) α D) (e : α) :
    Matrix (β × Fin N) (α × β) D :=
  Matrix.of fun i j => if i.1 = j.2 then base (e, i.2) j.1 else 0

/-- Repeat the selected base column in the evaluation copies. -/
def repeatBaseColWindow [Zero D] (base : Matrix (α × Fin N) α D) (e : α) :
    Matrix ((α × β) × Fin N) β D :=
  Matrix.of fun i j => if i.1.2 = j then base (i.1.1, i.2) e else 0

/-- Repeating the stored row commutes with truncation. -/
theorem repeatBaseRowWindow_eq [DivisionRing D] {h : ℕ}
    (base : Matrix (Fin h) (Fin h) (Laur D)) (e : Fin h) :
    repeatBaseRowWindow (β := β) (truncColumns N base) e =
      truncColumns N (repeatRow (fun j => base e j)) := by
  refine Matrix.ext fun i j => ?_
  change (if i.1 = j.2 then coeffL (base e j.1) i.2 else 0) =
    coeffL (if i.1 = j.2 then base e j.1 else 0) i.2
  split_ifs
  · rfl
  · rw [coeffL_zero]

/-- Repeating the stored column commutes with truncation. -/
theorem repeatBaseColWindow_eq [DivisionRing D] {h : ℕ}
    (base : Matrix (Fin h) (Fin h) (Laur D)) (e : Fin h) :
    repeatBaseColWindow (β := β) (truncColumns N base) e =
      truncColumns N (repeatCol (fun i => base i e)) := by
  refine Matrix.ext fun i j => ?_
  change (if i.1.2 = j then coeffL (base i.1.1 e) i.2 else 0) =
    coeffL (if i.1.2 = j then base i.1.1 e else 0) i.2
  split_ifs
  · rfl
  · rw [coeffL_zero]

end Readback

section Tensor

variable {D : Type} {ι α β : Type*} [Fintype ι] {N : ℕ}

/-- Evaluate the contracted coefficient windows at the constant target tuple. -/
def tensorWindow [Semiring D] (C : ι → Matrix (α × Fin N) α D) (Y : ι → Matrix β β D) :
    Matrix ((α × β) × Fin N) (α × β) D :=
  Matrix.of fun i j => ∑ k, C k (i.1.1, i.2) j.1 * Y k i.1.2 j.2

variable [DivisionRing D] {K : Type*} [Field K] [Algebra K (Laur D)]

/-- Tensor evaluation at central constant matrices commutes with taking windows. -/
theorem tensorWindow_eq (C : ι → Matrix α α (Laur D)) (X : ι → Matrix β β K)
    (Y : ι → Matrix β β D)
    (hY : ∀ k a b, algebraMap K (Laur D) (X k a b) = MNSeries.C (Y k a b)) :
    tensorWindow (fun k => truncColumns N (C k)) Y = truncColumns N (rectTensor C X) := by
  refine Matrix.ext fun i j => ?_
  simp only [tensorWindow, Matrix.of_apply, truncColumns, rectTensor, coeffL_sum, hY, coeffL_mul_C]

/-- The assembled convolution matrix depends only on the windows of the contracted
coefficients and on the constant target tuple. -/
theorem bitTensorWindow_eq (bit : ι → Bool) (C : ι → Matrix α α (Laur D))
    (X : ι → Matrix β β K) (Y : ι → Matrix β β D)
    (hC : ∀ k, IsIntMat (C k))
    (hY : ∀ k a b, algebraMap K (Laur D) (X k a b) = MNSeries.C (Y k a b)) :
    convolutionWindow (tensorWindow (fun k => shiftWindow (bit k).toNat (truncColumns N (C k))) Y) =
      truncMat N (rectTensor (fun k => piScale ((bit k).toNat) (C k)) X) := by
  simp only [shiftWindow_eq _ _ (hC _), tensorWindow_eq _ X Y hY, convolutionWindow_eq]

end Tensor

end Counting.FixedJoin
