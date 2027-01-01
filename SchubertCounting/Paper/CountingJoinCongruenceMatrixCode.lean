module

public import SchubertCounting.Paper.CountingJoinCongruenceCode
public import SchubertCounting.Paper.CountingFPCanonCancel

/-! # The coded solver on matrices with named row and column indices -/

@[expose] public section

namespace Counting.FixedJoin

open CanonFP FPLinearAlgebra Matrix

section Ordinal

variable {m n p k : ℕ}

private theorem matrixColumn_solves {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin m) (Fin k) K) (X : Matrix (Fin n) (Fin k) K)
    (hX : A * X = B) {j : ℕ} (hj : j < k) :
    Solves (padRect A) m n (extZero fun i => X i ⟨j, hj⟩) (fun i => padRect B i j) := by
  intro i hi
  rw [← Fin.sum_univ_eq_sum_range]
  have h := congrArg (fun W : Matrix (Fin m) (Fin k) K => W ⟨i, hi⟩ ⟨j, hj⟩) hX
  simpa [padRect, extZero, Matrix.mul_apply, hi, hj] using h

private theorem matrixColumn_eq {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin m) (Fin k) K) {j : ℕ} (hj : j < k) (x : ℕ → K)
    (hx : Solves (padRect A) m n x (fun i => padRect B i j)) (i : Fin m) :
    ∑ l : Fin n, A i l * x l.val = B i ⟨j, hj⟩ := by
  have h := hx i.val i.isLt
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [padRect, hj] using h

variable {K : Type*} [Field K] [DecidableEq K]

/-- Solve the finite congruence one right-hand side at a time, setting free variables to zero. -/
def congruenceColumns (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin k) K) :
    Matrix (Fin n) (Fin k) K :=
  Matrix.of fun i j =>
    let R := gjRun m (n + 1) (augMat (padRect A) (fun p => padRect B p j.val) n)
    solveVec R n (rowStart R m (n + 1)) i.val

/-- The typed coefficient solver solves every consistent system. -/
theorem congruenceColumns_solves (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin k) K)
    (h : ∃ X, A * X = B) : A * congruenceColumns A B = B := by
  obtain ⟨X, hX⟩ := h
  refine Matrix.ext fun i j => ?_
  let y := fun p => padRect B p j.val
  let R := gjRun m (n + 1) (augMat (padRect A) y n)
  let r := rowStart R m (n + 1)
  have hfree : pivAt R (n + 1) r n = r := by
    by_contra hp
    exact not_solves_of_piv m n (padRect A) y hp _ (matrixColumn_solves A B X hX j.isLt)
  exact matrixColumn_eq A B j.isLt _ (solves_of_free m n (padRect A) y hfree) i

/-- Solve and read back a finite coefficient congruence. -/
def congruenceReadFin (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin k) K)
    (C : Matrix (Fin p) (Fin n) K) : Matrix (Fin p) (Fin k) K :=
  C * congruenceColumns A B

/-- If `A X = B` is solvable and every solution has `C X = Z`, the read-back congruence output is
`Z`. -/
theorem congruenceReadFin_eq (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin k) K)
    (C : Matrix (Fin p) (Fin n) K) (Z : Matrix (Fin p) (Fin k) K)
    (h : (∃ X : Matrix (Fin n) (Fin k) K, A * X = B) ∧
      ∀ X : Matrix (Fin n) (Fin k) K, A * X = B → C * X = Z) :
    congruenceReadFin A B C = Z :=
  h.2 _ (congruenceColumns_solves A B h.1)

variable {F : FieldCode} {z : List Bool}

/-- On ordinal-indexed matrices, a solvable system and solution-independent left readback
certify the code returned by the congruence solver. -/
theorem congruenceReadS_fin (A : Matrix (Fin m) (Fin n) (F.K z))
    (B : Matrix (Fin m) (Fin k) (F.K z)) (C : Matrix (Fin p) (Fin n) (F.K z))
    (Z : Matrix (Fin p) (Fin k) (F.K z))
    (h : (∃ X : Matrix (Fin n) (Fin k) (F.K z), A * X = B) ∧
      ∀ X : Matrix (Fin n) (Fin k) (F.K z), A * X = B → C * X = Z) :
    congruenceReadS F z (F.matEnc z (padRect A) m n) (F.matEnc z (padRect B) m k)
      (F.matEnc z (padRect C) p n) m n p k = F.matEnc z (padRect Z) p k := by
  obtain ⟨⟨X₀, hX₀⟩, hAll⟩ := h
  apply congruenceReadS_enc
  · intro j hj
    exact ⟨_, matrixColumn_solves A B X₀ hX₀ hj⟩
  · intro j hj x hx i hi
    let j₀ : Fin k := ⟨j, hj⟩
    let X : Matrix (Fin n) (Fin k) (F.K z) :=
      Matrix.of fun l s => if s = j₀ then x l.val else X₀ l s
    have hAX : A * X = B := by
      refine Matrix.ext fun a b => ?_
      by_cases hb : b = j₀
      · subst b
        simpa [X, Matrix.mul_apply] using matrixColumn_eq A B hj x hx a
      · have h := congrArg (fun W : Matrix (Fin m) (Fin k) (F.K z) => W a b) hX₀
        simpa [X, hb, Matrix.mul_apply] using h
    have hOut := congrArg (fun W : Matrix (Fin p) (Fin k) (F.K z) => W ⟨i, hi⟩ j₀)
      (hAll X hAX)
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [X, j₀, padRect, hi, hj, Matrix.mul_apply] using hOut

end Ordinal

section Named

variable {F : FieldCode} {z : List Bool} {M N P K : Type*} {m n p k : ℕ}

/-- Encode a matrix using prescribed row and column enumerations. -/
def congruenceMatrixCode (em : Fin m ≃ M) (en : Fin n ≃ N)
    (A : Matrix M N (F.K z)) : List Bool :=
  F.matEnc z (padRect (A.submatrix em en)) m n

private theorem submatrix_equiv_injective {R : Type*} (em : Fin m ≃ M) (en : Fin n ≃ N) :
    Function.Injective (fun A : Matrix M N R => A.submatrix em en) := by
  intro A B h
  refine Matrix.ext fun i j => ?_
  have hh := congrArg (fun W : Matrix (Fin m) (Fin n) R => W (em.symm i) (en.symm j)) h
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using hh

variable {E : Type*} [Field E]

private theorem congruenceSystem_submatrix [Fintype N]
    (em : Fin m ≃ M) (en : Fin n ≃ N) (ep : Fin p ≃ P) (ek : Fin k ≃ K)
    (A : Matrix M N E) (B : Matrix M K E) (C : Matrix P N E) (Z : Matrix P K E)
    (h : (∃ X : Matrix N K E, A * X = B) ∧
      ∀ X : Matrix N K E, A * X = B → C * X = Z) :
    (∃ X : Matrix (Fin n) (Fin k) E, A.submatrix em en * X = B.submatrix em ek) ∧
      ∀ X : Matrix (Fin n) (Fin k) E, A.submatrix em en * X = B.submatrix em ek →
        C.submatrix ep en * X = Z.submatrix ep ek := by
  obtain ⟨⟨X₀, hX₀⟩, hAll⟩ := h
  constructor
  · refine ⟨X₀.submatrix en ek, ?_⟩
    rw [Matrix.submatrix_mul_equiv _ _ em en ek, hX₀]
  · intro X hX
    let X' : Matrix N K E := X.submatrix en.symm ek.symm
    have hEq : X'.submatrix en ek = X := by
      refine Matrix.ext fun i j => ?_
      change X (en.symm (en i)) (ek.symm (ek j)) = X i j
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hAX : A * X' = B := by
      apply submatrix_equiv_injective em ek
      change (A * X').submatrix em ek = B.submatrix em ek
      rw [← Matrix.submatrix_mul_equiv _ _ em en ek, hEq, hX]
    rw [← hEq, Matrix.submatrix_mul_equiv _ _ ep en ek, hAll X' hAX]

variable [DecidableEq E]

/-- Solve the congruence and use the prescribed enumerations to read its output. -/
def congruenceReadMatrix
    (em : Fin m ≃ M) (en : Fin n ≃ N) (ep : Fin p ≃ P) (ek : Fin k ≃ K)
    (A : Matrix M N E) (B : Matrix M K E) (C : Matrix P N E) : Matrix P K E :=
  (congruenceReadFin (A.submatrix em en) (B.submatrix em ek) (C.submatrix ep en)).submatrix
      ep.symm ek.symm

/-- If `A X = B` is solvable and every solution has `C X = Z`, the output read through the
enumerations is `Z`. -/
theorem congruenceReadMatrix_eq [Fintype N]
    (em : Fin m ≃ M) (en : Fin n ≃ N) (ep : Fin p ≃ P) (ek : Fin k ≃ K)
    (A : Matrix M N E) (B : Matrix M K E) (C : Matrix P N E) (Z : Matrix P K E)
    (h : (∃ X : Matrix N K E, A * X = B) ∧
      ∀ X : Matrix N K E, A * X = B → C * X = Z) :
    congruenceReadMatrix em en ep ek A B C = Z := by
  unfold congruenceReadMatrix
  rw [congruenceReadFin_eq _ _ _ _ (congruenceSystem_submatrix em en ep ek A B C Z h)]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]


/-- The coded solver respects prescribed index enumerations. -/
theorem congruenceReadS_matrix [Fintype N]
    (em : Fin m ≃ M) (en : Fin n ≃ N) (ep : Fin p ≃ P) (ek : Fin k ≃ K)
    (A : Matrix M N (F.K z)) (B : Matrix M K (F.K z))
    (C : Matrix P N (F.K z)) (Z : Matrix P K (F.K z))
    (h : (∃ X : Matrix N K (F.K z), A * X = B) ∧
      ∀ X : Matrix N K (F.K z), A * X = B → C * X = Z) :
    congruenceReadS F z (congruenceMatrixCode em en A) (congruenceMatrixCode em ek B)
      (congruenceMatrixCode ep en C) m n p k = congruenceMatrixCode ep ek Z := by
  unfold congruenceMatrixCode
  apply congruenceReadS_fin
  exact congruenceSystem_submatrix em en ep ek A B C Z h

end Named

end Counting.FixedJoin
