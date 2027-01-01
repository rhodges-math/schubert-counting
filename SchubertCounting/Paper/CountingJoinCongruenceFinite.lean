module

public import SchubertCounting.Paper.CountingJoinCongruenceTables
public import SchubertCounting.Paper.CountingJoinCongruenceWindows
public import SchubertCounting.Paper.CountingJoinCongruenceMatrixCode

/-! # The exact digit update from finite stored windows -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra Matrix SkewFields

section Finite

variable {D : Type} [Ring D] {ι β : Type*} [Fintype ι] [DecidableEq β] {N h : ℕ}

/-- The input coefficient windows at the base and the two kinds of joins. -/
structure StoredJoinWindows (ι : Type*) (D : Type) (N h : ℕ) where
  /-- The coefficient window at the base point. -/
  base : Matrix (Fin h × Fin N) (Fin h) D
  /-- The coefficient window at the join of each single letter. -/
  individual : ι → Matrix (Fin h × Fin N) (Fin h) D
  /-- The coefficient window at the simultaneous join of all letters. -/
  simultaneous : Matrix (Fin h × Fin N) (Fin h) D

/-- Assemble the coefficient matrix for the bit update using the stored windows. -/
def finiteJoinSystem (S : StoredJoinWindows ι D N h) (e : Fin h) (bit : Option ι → Bool)
    (Y : Option ι → Matrix β β D) :
    Matrix ((Fin h × β) × Fin N) ((Fin h × β) × Fin N) D :=
  convolutionWindow (tensorWindow
    (fun k => shiftWindow (bit k).toNat (contractedWindow S.base S.individual S.simultaneous e k))
        Y)

/-- Assemble the right-hand columns from the stored base value. -/
def finiteJoinCols (S : StoredJoinWindows ι D N h) (e : Fin h) (b : ℕ) :
    Matrix ((Fin h × β) × Fin N) β D :=
  shiftWindow b (repeatBaseColWindow S.base e)

/-- Assemble the left readback from the stored base value. -/
def finiteJoinReadback (S : StoredJoinWindows ι D N h) (e : Fin h) (b : ℕ) :
    Matrix (β × Fin N) ((Fin h × β) × Fin N) D :=
  convolutionWindow (shiftWindow b (repeatBaseRowWindow S.base e))

end Finite

section Specialization

variable {D : Type} {K ι β : Type*}
  [DivisionRing D] [Field K] [Algebra K (Laur D)] [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β] {N s h : ℕ}

omit [Fintype β] in
private theorem repeatRow_integral (u : Fin h → Laur D) (hu : ∀ i, IsIntL (u i)) :
    IsIntMat (repeatRow (α := β) u) := by
  intro i j
  change IsIntL (if i = j.2 then u j.1 else 0)
  split_ifs
  · exact hu _
  · exact isIntL_zero

omit [Fintype β] in
private theorem repeatCol_integral (v : Fin h → Laur D) (hv : ∀ i, IsIntL (v i)) :
    IsIntMat (repeatCol (α := β) v) := by
  intro i j
  change IsIntL (if i.2 = j then v i.1 else 0)
  split_ifs
  · exact hv _
  · exact isIntL_zero

/-- The assembled finite matrices satisfy the congruence and readback identities at the
target tuple. The row and column conditions come from the one-digit order comparison. -/
theorem finiteJoinSystem_spec (b : ℕ) (bit : Option ι → Bool)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur D))
    (T : ι → Matrix (Fin h) (Fin h) K) (X : ι → Matrix β β K)
    (J : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))ˣ)
    (A : (Matrix (Fin s × β) (Fin s × β) (Laur D))ˣ)
    (hJ : J.val = tensMat C (optLetter T))
    (hA : A.val = tensMat (fun k => piScale ((bit k).toNat) (C k)) (optLetter X))
    (u v : Fin s → Laur D) (e : Fin h)
    (hColumn : ∀ a : β, columnOrderDominates (rightSlice e ((J⁻¹).val * repeatCol v))
      ((piScale b ((A⁻¹).val * repeatCol v)).submatrix (fun i => (i, a)) id))
    (hRow : ∀ a : β, rowOrderDominates (leftSlice e (repeatRow u * (J⁻¹).val))
      ((piScale b (repeatRow u * (A⁻¹).val)).submatrix id (fun i => (i, a))))
    (Y : Option ι → Matrix β β D)
    (hY : ∀ k a b, algebraMap K (Laur D) (optLetter X k a b) = MNSeries.C (Y k a b))
    (base : Matrix (Fin h) (Fin h) (Laur D))
    (letters : ι → Matrix (Fin h) (Fin h) (Laur D))
    (sim : Matrix (Fin h) (Fin h) (Laur D))
    (hBase : base = repeatRow u * (J⁻¹).val * repeatCol v)
    (hLetters : ∀ j, letters j = upperOutput J
      (tensMat C (individual (some j) e : _ → Matrix (Fin h) (Fin h) K)) u v)
    (hSim : sim = upperOutput J (tensMat C (simultaneous T e)) u v)
    (hB : IsIntMat base) (hL : ∀ j, IsIntMat (letters j)) (hS : IsIntMat sim) :
    let S : StoredJoinWindows ι D N h :=
      ⟨truncColumns N base, fun j => truncColumns N (letters j), truncColumns N sim⟩
    (∃ W : Matrix ((Fin h × β) × Fin N) β D,
        finiteJoinSystem S e bit Y * W = finiteJoinCols S e b) ∧
      ∀ W : Matrix ((Fin h × β) × Fin N) β D,
          finiteJoinSystem S e bit Y * W = finiteJoinCols S e b →
        finiteJoinReadback S e b * W =
          truncColumns N (piScale (2 * (b : ℤ)) (repeatRow u * (A⁻¹).val * repeatCol v)) := by
  let S : StoredJoinWindows ι D N h :=
    ⟨truncColumns N base, fun j => truncColumns N (letters j), truncColumns N sim⟩
  have hSys : finiteJoinSystem S e bit Y =
      truncMat N
          (rectTensor (fun k => piScale ((bit k).toNat) (contractedCoeffs base letters sim e k))
        (optLetter X)) := by
    unfold finiteJoinSystem
    have hRead (k : Option ι) :
        contractedWindow S.base S.individual S.simultaneous e k =
          truncColumns N (contractedCoeffs base letters sim e k) :=
      contractedWindow_eq base letters sim e k
    simp only [hRead]
    exact bitTensorWindow_eq bit (contractedCoeffs base letters sim e) (optLetter X) Y
      (contractedCoeffs_integral base letters sim e hB hL hS) hY
  have hIn : finiteJoinCols (β := β) S e b =
      truncColumns N (piScale b (repeatCol fun i => base i e)) := by
    unfold finiteJoinCols
    change shiftWindow b (repeatBaseColWindow (truncColumns N base) e) = _
    rw [repeatBaseColWindow_eq, shiftWindow_eq]
    exact repeatCol_integral (β := β) _ fun i => hB i e
  have hOut : finiteJoinReadback (β := β) S e b =
      truncMat N (piScale b (repeatRow fun j => base e j)) := by
    unfold finiteJoinReadback
    change convolutionWindow (shiftWindow b (repeatBaseRowWindow (truncColumns N base) e)) = _
    rw [repeatBaseRowWindow_eq, shiftWindow_eq, convolutionWindow_eq]
    exact repeatRow_integral (β := β) _ fun j => hB e j
  have hhX (k : Option ι) (a b : β) : IsIntL (algebraMap K (Laur D) (optLetter X k a b)) :=
    hY k a b ▸ isIntL_C (Y k a b)
  change (∃ W : Matrix ((Fin h × β) × Fin N) β D,
      finiteJoinSystem S e bit Y * W = finiteJoinCols S e b) ∧
    ∀ W : Matrix ((Fin h × β) × Fin N) β D, finiteJoinSystem S e bit Y * W = finiteJoinCols S e b →
      finiteJoinReadback S e b * W =
        truncColumns N (piScale (2 * (b : ℤ)) (repeatRow u * (A⁻¹).val * repeatCol v))
  rw [hSys, hIn, hOut]
  have hLetters_eq : letters = fun j => upperOutput J
      (tensMat C (individual (some j) e : _ → Matrix (Fin h) (Fin h) K)) u v := funext hLetters
  rw [hBase] at hB
  rw [hLetters_eq] at hL
  rw [hSim] at hS
  rw [hBase, hLetters_eq, hSim]
  exact bit_congruence_from_tables N b bit C T X J A hJ hA u v e hColumn hRow hhX hB hL hS

end Specialization

section Coded

variable {F : FieldCode} {z : List Bool} {ι β : Type*} [Fintype ι] [Fintype β]
  [DecidableEq β] {N h n p k : ℕ}

end Coded

end Counting.FixedJoin
