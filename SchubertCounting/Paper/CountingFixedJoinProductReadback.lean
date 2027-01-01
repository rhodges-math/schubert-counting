module

public import SchubertCounting.Paper.CountingFixedJoinProductSolve
public import SchubertCounting.Paper.CountingLatticeFlat

/-! # Exact finite reads of Laurent matrices with a passive matrix factor -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E γ : Type} [DivisionRing E] {m n p q : Type*} {N : ℕ}

/-- A coefficient window in which the passive rows and columns form a matrix entry. -/
def passiveWindow (N : ℕ) (A : Matrix (m × γ) (n × γ) (Laur E)) :
    Matrix (m × Fin N) n (Matrix γ γ E) :=
  Matrix.of fun i j => Matrix.of fun a b => coeffL (A (i.1, a) (j, b)) i.2

/-- The reindexing `(m × Fin N) × γ ≃ (m × γ) × Fin N` that exchanges the passive and degree
indices. -/
def windowCopyIndex (m γ : Type*) (N : ℕ) :
    (m × Fin N) × γ ≃ (m × γ) × Fin N where
  toFun i := ((i.1.1, i.2), i.1.2)
  invFun i := ((i.1.1, i.2), i.1.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- The coefficient window is the ordinary window with the passive index moved outside
its degree index. -/
theorem flatMat_passiveWindow (A : Matrix (m × γ) (n × γ) (Laur E)) :
    flatMat (passiveWindow N A) =
      (truncColumns N A).submatrix (windowCopyIndex m γ N) id := rfl

/-- The flattened convolution matrix has exactly the ordinary coefficient convolution. -/
theorem flatMat_convolution_passiveWindow (A : Matrix (m × γ) (n × γ) (Laur E)) :
    flatMat (convolutionWindow (passiveWindow N A)) =
      (truncMat N A).submatrix (windowCopyIndex m γ N) (windowCopyIndex n γ N) := by
  refine Matrix.ext fun i j => ?_
  by_cases hd : j.1.2.val ≤ i.1.2.val
  · have hd' : j.1.2 ≤ i.1.2 := hd
    simp [flatMat, convolutionWindow, passiveWindow, windowCopyIndex, truncMat, hd, hd',
        Int.ofNat_sub hd]
  · have hd' : ¬ j.1.2 ≤ i.1.2 := hd
    simp [flatMat, convolutionWindow, windowCopyIndex, truncMat, hd, hd']

/-- Shifting a passive matrix window agrees with scaling before taking coefficients. -/
theorem shift_passiveWindow (A : Matrix (m × γ) (n × γ) (Laur E)) (hA : IsIntMat A) (d : ℕ) :
    shiftWindow d (passiveWindow N A) = passiveWindow N (piScale d A) := by
  refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
  by_cases hd : d ≤ i.2.val
  · simp [shiftWindow, passiveWindow, piScale, coeffL_piPow_mul, hd, Int.ofNat_sub hd]
  · have h := hA (i.1, a) (j, b) ((i.2 : ℤ) - d) (by omega)
    simp [shiftWindow, passiveWindow, piScale, coeffL_piPow_mul, hd, h]

omit [DivisionRing E] in
private theorem flatMat_injective :
    Function.Injective (flatMat : Matrix m n (Matrix γ γ E) → Matrix (m × γ) (n × γ) E) := by
  intro A B h
  refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
  exact congrArg (fun C : Matrix (m × γ) (n × γ) E => C (i, a) (j, b)) h

/-- A consistent scalar coefficient system with unique readback has the same properties
in the blocked coefficient windows used by the first-list update. -/
theorem passiveWindow_congruence [Fintype n] [Fintype γ]
    (A : Matrix (m × γ) (n × γ) (Laur E)) (B : Matrix (m × γ) (q × γ) (Laur E))
    (C : Matrix (p × γ) (n × γ) (Laur E)) (Z : Matrix (p × γ) (q × γ) (Laur E))
    (h : (∃ W : Matrix ((n × γ) × Fin N) (q × γ) E, truncMat N A * W = truncColumns N B) ∧
      ∀ W, truncMat N A * W = truncColumns N B → truncMat N C * W = truncColumns N Z) :
    (∃ W : Matrix (n × Fin N) q (Matrix γ γ E),
      convolutionWindow (passiveWindow N A) * W = passiveWindow N B) ∧
      ∀ W, convolutionWindow (passiveWindow N A) * W = passiveWindow N B →
        convolutionWindow (passiveWindow N C) * W = passiveWindow N Z := by
  let en := windowCopyIndex n γ N
  obtain ⟨⟨W, hW⟩, hAll⟩ := h
  constructor
  · let W' : Matrix (n × Fin N) q (Matrix γ γ E) :=
      Matrix.of fun i j => Matrix.of fun a b => W (en (i, a)) (j, b)
    have he : flatMat W' = W.submatrix en id := rfl
    refine ⟨W', flatMat_injective ?_⟩
    rw [flatMatBlk_mul, flatMat_convolution_passiveWindow, he, flatMat_passiveWindow,
      Matrix.submatrix_mul_equiv, hW]
  · intro W' hW'
    let W : Matrix ((n × γ) × Fin N) (q × γ) E := (flatMat W').submatrix en.symm id
    have he : W.submatrix en id = flatMat W' := by
      refine Matrix.ext fun i j => ?_
      change flatMat W' (en.symm (en i)) j = flatMat W' i j
      rw [Equiv.symm_apply_apply]
    have hi := congrArg flatMat hW'
    rw [flatMatBlk_mul, flatMat_convolution_passiveWindow, ← he, flatMat_passiveWindow,
      Matrix.submatrix_mul_equiv] at hi
    have hAW : truncMat N A * W = truncColumns N B := by
      refine Matrix.ext fun i j => ?_
      have hh := congrArg (fun M : Matrix ((m × Fin N) × γ) (q × γ) E =>
        M ((windowCopyIndex m γ N).symm i) j) hi
      simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] using hh
    apply flatMat_injective
    rw [flatMatBlk_mul, flatMat_convolution_passiveWindow, ← he, flatMat_passiveWindow,
      Matrix.submatrix_mul_equiv, hAll W hAW]

end Counting.FixedJoin
