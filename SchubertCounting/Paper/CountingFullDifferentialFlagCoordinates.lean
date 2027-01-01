module

public import SchubertCounting.Paper.CountingFullDifferentialFlagTensor
public import SchubertCounting.Paper.CountingFullDifferentialCoefficientChange
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # The common logarithmic tensor in the opposite-diagonal coordinates -/

@[expose] public section

namespace Counting.FullDifferential

open Matrix
open scoped TensorProduct

variable {V : Type*}

private def appendListEquiv (l r : List V) : Fin (l ++ r).length ≃ Fin l.length ⊕ Fin r.length :=
  (finCongr List.length_append).trans finSumFinEquiv.symm

private theorem appendListEquiv_get (l r : List V) (i : Fin l.length ⊕ Fin r.length) :
    (l ++ r)[((appendListEquiv l r).symm i).val] = Sum.elim l.get r.get i := by
  cases i with
  | inl j =>
      have hj := j.isLt
      change (l ++ r)[j.val] = l[j.val]
      exact List.getElem_append_left hj
  | inr j =>
      have hj := j.isLt
      change (l ++ r)[l.length + j.val] = r[j.val]
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private def diagonalBlockListEquiv {d : ℕ} (l r : List V) (δ : Fin d → V) :
    Fin (l ++ r).length ⊕ Fin d ≃ Fin (l ++ (List.ofFn δ ++ r)).length :=
  (Equiv.sumCongr (appendListEquiv l r) (finCongr (List.length_ofFn.symm))).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumCongr (Equiv.refl _) (appendListEquiv (List.ofFn δ) r).symm).trans
          (appendListEquiv l (List.ofFn δ ++ r)).symm)))

private theorem diagonalBlockListEquiv_get {d : ℕ} (l r : List V) (δ : Fin d → V) :
    (l ++ (List.ofFn δ ++ r)).get ∘ diagonalBlockListEquiv l r δ =
      Sum.elim (l ++ r).get δ := by
  funext i
  cases i with
  | inl i =>
      obtain ⟨j, rfl⟩ := (appendListEquiv l r).symm.surjective i
      cases j <;>
        simp [diagonalBlockListEquiv, appendListEquiv_get]
  | inr i =>
      simp [diagonalBlockListEquiv, appendListEquiv_get]

variable {R : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Reordering the list places the omissions first and the diagonal last without
changing the determinant of the tensor coefficients. -/
theorem exists_logTensorMatrix_diagonal_last {d : ℕ} (l r : List V) (δ : Fin d → V)
    (C : Matrix (Fin (l ++ (List.ofFn δ ++ r)).length) (Fin (l ++ (List.ofFn δ ++ r)).length) ℤ)
    (hC : C.det = 1) :
    ∃ A : Matrix (Fin (l ++ r).length ⊕ Fin d) (Fin (l ++ r).length ⊕ Fin d) ℤ,
      A.det = 1 ∧ logTensorMatrix (R := R) (l ++ (List.ofFn δ ++ r)).get C =
        logTensorMatrix (Sum.elim (l ++ r).get δ) A := by
  let e := diagonalBlockListEquiv l r δ
  have he := logTensorMatrix_reindex (R := R) e.symm (l ++ (List.ofFn δ ++ r)).get C
  change logTensorMatrix (R := R) ((l ++ (List.ofFn δ ++ r)).get ∘ e)
    (C.reindex e.symm e.symm) = logTensorMatrix (l ++ (List.ofFn δ ++ r)).get C at he
  rw [diagonalBlockListEquiv_get] at he
  exact ⟨C.reindex e.symm e.symm, (Matrix.det_reindex_self _ _).trans hC, he.symm⟩

end Counting.FullDifferential

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K Γ V W : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module K W] [Module k W]

/-- The common tensor is represented with determinant one in the flag coordinates,
including the opposite diagonal, with the omissions ordered by their chart words. -/
theorem ThreeFlagSpanData.exists_flag_coordinate_log_tensor
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G) (D : Derivation k K W)
    (hb : InUpperBorel b) (he : g * G = F * b) (hgl : ∀ i j, i < j → g i j = 0)
    (hgd : ∀ i, g i i ≠ 0) :
    let δ := matrixDiagonalLogPivots D data.target.target
    let x := chartOmissionLogs D data.firstPath.steps data.firstPath.coeff
    let y := chartOmissionLogs D data.secondPath.steps data.secondPath.coeff
    let z := chartOmissionLogs D data.thirdPath.steps data.thirdPath.coeff
    let d := matrixDiagonalLogPivots D data.target.diagonal
    let o := y ++ (x.reverse ++ z)
    let I := Fin o.length ⊕ Fin (m + 1)
    ∃ C : Matrix I I ℤ, C.det = 1 ∧
      matrixLogExchangeTensor D data.target.target + logPivotPairing δ δ =
        logTensorMatrix (R := K) (Sum.elim o.get d) C := by
  intro δ x y z d o I
  obtain ⟨C, hC, hT, ρ, hρ⟩ :=
      data.exists_flag_log_tensor_diagonal_shift D hb he hgl hgd
  let p := y ++ List.ofFn δ ++ x.reverse ++ z
  let p' := y ++ (List.ofFn δ ++ (x.reverse ++ z))
  let T := matrixLogExchangeTensor D data.target.target + logPivotPairing δ δ
  have hBasis : ∃ C : Matrix (Fin p.length) (Fin p.length) ℤ, C.det = 1 ∧
      T = logTensorMatrix (R := K) p.get C := ⟨C, hC, hT⟩
  have hp : p = p' := by simp only [p, p', List.append_assoc]
  rw [hp] at hBasis
  obtain ⟨A, hA, hTA⟩ := hBasis
  obtain ⟨B, hB, hTB⟩ := exists_logTensorMatrix_diagonal_last (R := K) y (x.reverse ++ z) δ A hA
  have hShift (i) : δ i - d (ρ i) ∈ AddSubgroup.closure (Set.range o.get) := by
    refine AddSubgroup.closure_mono ?_ (hρ i)
    intro j hj
    have hj' : j ∈ o := by
      simp only [o, List.mem_append, List.mem_reverse] at ⊢
      change j ∈ x ++ y ++ z at hj
      simp only [List.mem_append] at hj
      rcases hj with (hx | hy) | hz
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hy
      · exact Or.inr (Or.inr hz)
    exact List.mem_iff_get.mp hj'
  obtain ⟨C', hC', hTC'⟩ := exists_logTensorMatrix_opposite (R := K) o.get δ d B hB ρ hShift
  exact ⟨C', hC', hTA.trans (hTB.trans hTC')⟩

end Counting
