module

public import SchubertCounting.Paper.CountingCoeffPathBorder
public import SchubertCounting.Paper.CountingFPNormRankSys
public import SchubertCounting.Paper.CountingLetterRankTensor

/-!
# Bordered identities under tensor substitution

An equality between the output of a full affine system and a constant matrix makes the bordered
rank equal to the pivot size. The free-letter rank bound persists under every central tensor
substitution. When the evaluated pivot remains full, the evaluated bordered relation follows.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S T ι G m n : Type*} [DivisionRing E] [DivisionRing S] [DivisionRing T]
  [Group G] [Fintype ι] [DecidableEq ι]

/-- Border the coefficient matrices by constant input and output blocks. -/
def borderPencil (C : Option ι → Matrix m m E) (B : Matrix m n E) (U : Matrix n m E)
    (D : Matrix n n E) : Option ι → Matrix (m ⊕ n) (m ⊕ n) E
  | none => fromBlocks (C none) B U D
  | some i => fromBlocks (C (some i)) 0 0 0

/-- The generic evaluation of a bordered pencil. -/
theorem pencil_borderPencil {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (C : Option ι → Matrix m m E)
    (B : Matrix m n E) (U : Matrix n m E) (D : Matrix n n E) :
    F.pencil (borderPencil C B U D) =
      fromBlocks (F.pencil C) (B.map φ) (U.map φ) (D.map φ) := by
  ext (i | i) (j | j) <;> simp [LetterCoefficients.pencil, evalDivisionPencil, borderPencil]

/-- The tensor block of a constant coefficient matrix with the constant-letter substitution. -/
def tensorBorderBlock {h : ℕ} (ψ : E →+* T) (B : Matrix m n E) (Y : Matrix (Fin h) (Fin h) T) :
    Matrix (m × Fin h) (n × Fin h) T :=
  Matrix.of fun p q => ψ (B p.1 q.1) * Y p.2 q.2

omit [DecidableEq ι] in
/-- The blocks of a tensor-substituted bordered pencil, after grouping the indices. -/
theorem divisionPencilTensor_borderPencil {h : ℕ} (ψ : E →+* T)
    (C : Option ι → Matrix m m E) (B : Matrix m n E) (U : Matrix n m E) (D : Matrix n n E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) :
    (divisionPencilTensor ψ (borderPencil C B U D) Y).submatrix
      (Equiv.sumProdDistrib m n (Fin h)).symm (Equiv.sumProdDistrib m n (Fin h)).symm =
      fromBlocks (divisionPencilTensor ψ C Y) (tensorBorderBlock ψ B (Y none))
        (tensorBorderBlock ψ U (Y none)) (tensorBorderBlock ψ D (Y none)) := by
  ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;>
    simp [divisionPencilTensor, borderPencil, tensorBorderBlock, Fintype.sum_option]

/-- The tensor rank bound on any finite index type. -/
theorem letterTensor_rank_le_reindex {σ : Type*} [Fintype σ] {h : ℕ}
    {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (ψ : E →+* T) (C : Option ι → Matrix σ σ E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) (hY : ∀ f a b c, Commute (Y f a b) (ψ c)) :
    rightRank (divisionPencilTensor ψ C Y) ≤ rightRank (F.pencil C) * h := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let e' : Fin (Fintype.card σ) × Fin h ≃ σ × Fin h := Equiv.prodCongr e (Equiv.refl _)
  have hRank := letterTensor_rank_le F ψ (fun f => (C f).submatrix e e) Y hY
  change rightRank ((divisionPencilTensor ψ C Y).submatrix e' e') ≤
    rightRank ((F.pencil C).submatrix e e) * h at hRank
  rwa [FPNormRank.rightRank_submatrix_equiv, FPNormRank.rightRank_submatrix_equiv] at hRank

variable [Fintype m] [DecidableEq m] [Fintype n]

/-- A bordered relation over the free letters holds at a tensor substitution where the pivot
pencil remains full. The constant ends carry the matrix substituted for the constant letter. -/
theorem border_identity_at_tensor {h : ℕ} {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
    (F : LetterCoefficients φ P word) (ψ : E →+* T)
    (C : Option ι → Matrix m m E) (B : Matrix m n E) (U : Matrix n m E) (D : Matrix n n E)
    (Y : Option ι → Matrix (Fin h) (Fin h) T) (hY : ∀ f a b c, Commute (Y f a b) (ψ c))
    {Ai : Matrix m m S} (hA : F.pencil C * Ai = 1)
    (hD : D.map φ = U.map φ * Ai * B.map φ)
    {Qi : Matrix (m × Fin h) (m × Fin h) T} (hQ : divisionPencilTensor ψ C Y * Qi = 1) :
    tensorBorderBlock ψ D (Y none) =
      tensorBorderBlock ψ U (Y none) * Qi * tensorBorderBlock ψ B (Y none) := by
  have hRank : rightRank (F.pencil (borderPencil C B U D)) ≤ Fintype.card m := by
    rw [pencil_borderPencil]
    exact (rightRank_border_le_iff hA (B.map φ) (U.map φ) (D.map φ)).2 hD
  have hBound := (letterTensor_rank_le_reindex F ψ (borderPencil C B U D) Y hY).trans
    (Nat.mul_le_mul_right h hRank)
  let e := (Equiv.sumProdDistrib m n (Fin h)).symm
  have he := FPNormRank.rightRank_submatrix_equiv (divisionPencilTensor ψ
      (borderPencil C B U D) Y) e e
  rw [← he, divisionPencilTensor_borderPencil] at hBound
  exact (rightRank_border_le_iff hQ _ _ _).1 (by simpa [Fintype.card_prod] using hBound)

end Counting
