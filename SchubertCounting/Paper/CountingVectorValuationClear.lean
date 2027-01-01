module

public import SchubertCounting.Paper.CountingVectorValuationOrder
public import SchubertCounting.Paper.CountingVectorValuationGauss

/-!
# The adjugate formula for `u L(qZ)⁻¹ v` (Corollary 6.13)

The entries of `L(qZ)` are polynomials of degree at most one in the variables `q_i`, with
coefficients in `F`. Put `Δ = det L(qZ)` and `P = u adj(L(qZ)) v`. Both are polynomials of total
degree at most `B = sh²`, and `Δ · u L(qZ)⁻¹ v = P`.

* `qSquarePoly`: the polynomial matrix `L(qZ)`, with `qSquare = qSquarePoly.map ofPoly`.
* `qOutputPoly`: the polynomial matrix `u adj(L(qZ)) v`.
* `det_mul_qOutput`: the adjugate formula.
-/

@[expose] public section

namespace Counting.VectorValuation

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields OrderPrice

noncomputable section

variable (k : Type) [Field k] {g r : ℕ} (h : ℕ) {σ : Type} [Fintype σ]
  (m : Fin g ⊕ Fin r → σ) {s : ℕ}

local notation "TF" => TensorGenField k (Fin g) (Fin r) h h
local notation "Ix" => ((Fin s × Fin h) × Fin h)
local notation "Ox" => ((Unit × Fin h) × Fin h)
local notation "X₀" => tensorGenericFirst k g r h h
local notation "Y₀" => tensorGenericSecond k g r h h

/-- **The polynomial matrix `L(qZ)`.** -/
def qSquarePoly (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) :
    Matrix Ix Ix (MvPolynomial σ TF) := fun P Q =>
  (if (P.1.2, P.2) = (Q.1.2, Q.2) then MvPolynomial.C (algebraMap k TF (C none P.1.1 Q.1.1))
    else 0) +
  ∑ l, MvPolynomial.C (algebraMap k TF (C (some l) P.1.1 Q.1.1)) *
    monomial (Finsupp.single (m l) 1) (Counting.tensorLetters X₀ Y₀ l (P.1.2, P.2) (Q.1.2, Q.2))

/-- The square over the fraction field is the image of the polynomial square. -/
theorem qSquare_eq_map (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) :
    qSquare k h m C = (qSquarePoly k h m C).map (ofPoly : Polys TF σ →+* Frac TF σ) := by
  refine Matrix.ext fun P Q => ?_
  simp only [qSquare, flatMat, qPencil, Incidence.evalOverRing, Matrix.add_apply,
    Matrix.sum_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, blockConst,
    RingHom.comp_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
    Matrix.map_apply, qSquarePoly, map_add, map_sum, map_mul, qLetter]
  congr 1
  split_ifs
  · rfl
  · exact (map_zero _).symm

omit [Fintype σ] in
/-- The entries of `L(qZ)` are small of degree one. -/
theorem small_qSquarePoly (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) (P Q : Ix) :
    Small m 1 (qSquarePoly k h m C P Q) := by
  refine Small.add ?_ (small_sum _ _ fun l _ => ?_)
  · split_ifs
    · exact small_C 1 _
    · simpa using small_C (m := m) 1 (0 : TF)
  · have hmon : Small m 1 (monomial (Finsupp.single (m l) 1)
        (Counting.tensorLetters X₀ Y₀ l (P.1.2, P.2) (Q.1.2, Q.2)) : MvPolynomial σ TF) := by
      refine ⟨?_, ?_⟩
      · rw [← C_mul_X_eq_monomial]
        refine Subalgebra.mul_mem _ ?_ (X_mem_supported.2 ⟨l, rfl⟩)
        rw [← MvPolynomial.algebraMap_eq]
        exact Subalgebra.algebraMap_mem _ _
      · exact (totalDegree_monomial_le _ _).trans (by simp)
    simpa using (small_C (m := m) 0 _).mul hmon

/-- **The numerator `u adj(L(qZ)) v`.** -/
def qOutputPoly (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) (u v : Fin s → k) :
    Matrix Ox Ox (MvPolynomial σ TF) :=
  let c : k →+* MvPolynomial σ TF := MvPolynomial.C.comp (algebraMap k TF)
  rankKronR (rankKronR (replicateRow Unit (c ∘ u))) * (qSquarePoly k h m C).adjugate *
    rankKronR (rankKronR (replicateCol Unit (c ∘ v)))

private theorem rankKronR_map {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β) {a b : Type*}
    {n : ℕ} (U : Matrix a b α) : (rankKronR (h := n) U).map f = rankKronR (U.map f) := by
  refine Matrix.ext fun ⟨i, p⟩ ⟨j, q⟩ => ?_
  by_cases hpq : p = q <;> simp [rankKronR, hpq]

variable {k h m}

/-- **The adjugate formula.** If `L(qZ)` is full, `Δ = det L(qZ)` is a nonzero polynomial and
`Δ · u L(qZ)⁻¹ v = u adj(L(qZ)) v`. -/
theorem det_mul_qOutput (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (Q : (Matrix Ix Ix (Frac TF σ))ˣ) (hQ : Q.val = qSquare k h m C) (u v : Fin s → k) :
    (qSquarePoly k h m C).det ≠ 0 ∧ ∀ i j,
      ofPoly (qSquarePoly k h m C).det * qOutput k h u v (Q⁻¹).val i j =
        ofPoly (qOutputPoly k h m C u v i j) := by
  let P := qSquarePoly k h m C
  let f : MvPolynomial σ TF →+* Frac TF σ := ofPoly
  have hQP : Q.val = P.map f := hQ.trans (qSquare_eq_map k h m C)
  have hMul : Q.val * P.adjugate.map f = Matrix.scalar Ix (f P.det) := by
    rw [hQP, ← Matrix.map_mul, Matrix.mul_adjugate]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [hij]
  have hAdj : P.adjugate.map f = (Q⁻¹).val * Matrix.scalar Ix (f P.det) := by
    rw [← hMul, ← Matrix.mul_assoc, Q.inv_mul, Matrix.one_mul]
  refine ⟨fun h0 => ?_, fun i j => ?_⟩
  · have hdet : f P.det = (f.mapMatrix P).det := RingHom.map_det (S := Frac TF σ) f P
    have hu : IsUnit (f.mapMatrix P).det := by
      change IsUnit (P.map f).det
      rw [← hQP]
      exact (Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit
    rw [← hdet, h0, map_zero] at hu
    exact not_isUnit_zero hu
  · have hOut : (qOutputPoly k h m C u v).map f =
        qOutput k h u v (Q⁻¹).val * Matrix.scalar Ox (f P.det) := by
      simp only [qOutputPoly, qOutput, Matrix.map_mul, rankKronR_map]
      have hcomm (M : Matrix Ix Ox (Frac TF σ)) :
          Matrix.scalar Ix (f P.det) * M = M * Matrix.scalar Ox (f P.det) := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        exact mul_comm (f P.det) (M a b)
      have hu : (replicateRow Unit (MvPolynomial.C.comp (algebraMap k TF) ∘ u)).map f =
          replicateRow Unit ((constantFraction (ι := σ)).comp (algebraMap k TF) ∘ u) :=
        Matrix.ext fun _ _ => rfl
      have hv : (replicateCol Unit (MvPolynomial.C.comp (algebraMap k TF) ∘ v)).map f =
          replicateCol Unit ((constantFraction (ι := σ)).comp (algebraMap k TF) ∘ v) :=
        Matrix.ext fun _ _ => rfl
      rw [hu, hv, show (qSquarePoly k h m C).adjugate.map f = _ from hAdj]
      simp only [Matrix.mul_assoc, hcomm]
    have hE := congrFun (congrFun hOut i) j
    rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.mul_diagonal] at hE
    exact (mul_comm (f P.det) (qOutput k h u v (Q⁻¹).val i j)).trans hE.symm

omit [Fintype σ] in
/-- The numerator is small of degree `B = sh²`. -/
theorem small_qOutputPoly (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (u v : Fin s → k) (i j : Ox) :
    Small m (s * h * h) (qOutputPoly k h m C u v i j) := by
  have hB : Fintype.card Ix = s * h * h := by simp
  have hA (a b : Ix) : Small m (s * h * h) ((qSquarePoly k h m C).adjugate a b) :=
    hB ▸ small_adjugate _ (small_qSquarePoly k h m C) a b
  have h0 : Small m 0 (0 : MvPolynomial σ TF) := by simpa using small_C (m := m) 0 (0 : TF)
  have hR (a : Ox) (b : Ix) : Small m 0 (rankKronR (rankKronR (replicateRow Unit
      ((MvPolynomial.C.comp (algebraMap k TF)) ∘ u))) a b) := by
    simp only [rankKronR]
    split_ifs
    · exact small_C 0 _
    · exact h0
    · exact h0
  have hC (b : Ix) (a : Ox) : Small m 0 (rankKronR (rankKronR (replicateCol Unit
      ((MvPolynomial.C.comp (algebraMap k TF)) ∘ v))) b a) := by
    simp only [rankKronR]
    split_ifs
    · exact small_C 0 _
    · exact h0
    · exact h0
  simp only [qOutputPoly, Matrix.mul_apply]
  refine small_sum _ _ fun b _ => ?_
  have h1 : Small m (s * h * h) (∑ a, rankKronR (rankKronR (replicateRow Unit
      ((MvPolynomial.C.comp (algebraMap k TF)) ∘ u))) i a * (qSquarePoly k h m C).adjugate a b) :=
    small_sum _ _ fun a _ => ((hR i a).mul (hA a b)).mono (by omega)
  exact (h1.mul (hC b j)).mono (by omega)

end

end Counting.VectorValuation
