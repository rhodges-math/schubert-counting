module

public import SchubertCounting.Paper.CountingCoeffPathTensorBorder

/-!
# Removing the constant-letter block in a bordered evaluation

A path tuple can put matrix units on the constant-letter edges. The constant-letter
matrix is then invertible, so its copied factors at the two ends cancel in a
vanishing bordered output.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S T m n : Type*} [DivisionRing E] [DivisionRing S] [DivisionRing T] {h : ℕ}

/-- Repeat the constant-letter matrix along the coefficient index. -/
def tensorConstant (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix (Fin h) (Fin h) T →+* Matrix (n × Fin h) (n × Fin h) T :=
  (Matrix.reindexRingEquiv T (Equiv.prodComm (Fin h) n)).toRingHom.comp
    ((Matrix.blockDiagonalRingHom (Fin h) n T).comp (Pi.constRingHom n _))

private theorem tensorConstant_apply [Fintype n] [DecidableEq n]
    (Y : Matrix (Fin h) (Fin h) T) (p q : n × Fin h) :
    tensorConstant n Y p q = if p.1 = q.1 then Y p.2 q.2 else 0 := rfl

/-- A tensor column or row factors through its constant-letter matrix on the right. -/
theorem tensorBorderBlock_const_right [Fintype n] [DecidableEq n] (ψ : E →+* T)
    (B : Matrix m n E) (Y : Matrix (Fin h) (Fin h) T) :
    tensorBorderBlock ψ B 1 * tensorConstant n Y = tensorBorderBlock ψ B Y := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp [tensorConstant_apply, tensorBorderBlock, Matrix.one_apply, mul_ite, ite_mul]
  · intro i _ hi
    simp [tensorConstant_apply, hi]
  · simp

/-- For central entries the constant-letter factor can be taken on the left. -/
theorem tensorBorderBlock_const_left [Fintype m] [DecidableEq m] (ψ : E →+* T)
    (B : Matrix m n E) (Y : Matrix (Fin h) (Fin h) T)
    (hY : ∀ a b c, Commute (Y a b) (ψ c)) :
    tensorConstant m Y * tensorBorderBlock ψ B 1 = tensorBorderBlock ψ B Y := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simpa [tensorConstant_apply, tensorBorderBlock, Matrix.one_apply, mul_ite] using
      (hY p.2 q.2 (B p.1 q.1)).eq
  · intro i _ hi
    simp [tensorConstant_apply, Ne.symm hi]
  · simp

variable {ι G : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A vanishing scalar-system output stays zero at every full tensor point with invertible
constant letter, with the usual input and output maps on the copied states. -/
theorem zero_output_at_tensor {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (ψ : E →+* T)
    (C : Option ι → Matrix m m E) (B : Matrix m n E) (U : Matrix n m E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) (hY : ∀ f a b c, Commute (Y f a b) (ψ c))
    (h0 : IsUnit (Y none)) {Ai : Matrix m m S} (hA : F.pencil C * Ai = 1)
    (hD : U.map φ * Ai * B.map φ = 0)
    {Qi : Matrix (m × Fin h) (m × Fin h) T} (hQ : divisionPencilTensor ψ C Y * Qi = 1) :
    tensorBorderBlock ψ U (1 : Matrix (Fin h) (Fin h) T) * Qi *
      tensorBorderBlock ψ B (1 : Matrix (Fin h) (Fin h) T) = 0 := by
  have hIdentity := border_identity_at_tensor F ψ C B U 0 Y hY hA (by simpa using hD.symm) hQ
  have hz : tensorBorderBlock ψ (0 : Matrix n n E) (Y none) = 0 := by
    refine Matrix.ext fun p q => ?_
    simp [tensorBorderBlock]
  rw [hz, ← tensorBorderBlock_const_left ψ U (Y none) (hY none),
    ← tensorBorderBlock_const_right ψ B (Y none)] at hIdentity
  let Z := tensorBorderBlock ψ U (1 : Matrix (Fin h) (Fin h) T) * Qi *
    tensorBorderBlock ψ B (1 : Matrix (Fin h) (Fin h) T)
  let W := tensorConstant n (Y none)
  have hWZ : W * Z * W = 0 := by simpa only [W, Z, Matrix.mul_assoc] using hIdentity.symm
  obtain ⟨w, hw⟩ := h0.map (tensorConstant n)
  have hwZ : (w : Matrix _ _ T) * Z * (w : Matrix _ _ T) = 0 := by
    rwa [hw]
  change Z = 0
  calc
    Z = ((↑w⁻¹ : Matrix _ _ T) * (w : Matrix _ _ T)) * Z *
        ((w : Matrix _ _ T) * (↑w⁻¹ : Matrix _ _ T)) := by
      rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
    _ = (↑w⁻¹ : Matrix _ _ T) * ((w : Matrix _ _ T) * Z * (w : Matrix _ _ T)) *
        (↑w⁻¹ : Matrix _ _ T) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hwZ, Matrix.mul_zero, Matrix.zero_mul]

end Counting
