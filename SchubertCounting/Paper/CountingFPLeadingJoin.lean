module

public import SchubertCounting.Paper.CountingFPNormRankSys

/-! # Joining two signed systems along a matrix product

The first system receives the output of the second. The connecting unknowns copy that
output. Its square is block triangular, and its output is the product of the two original
outputs.
-/

@[expose] public section

namespace Counting.LeadingCode

open SkewFields Matrix FPNormRank

variable {k : Type} [Field k] {g : ℕ} {m h n p q : Type}

variable (S : LinSystem k (Fin g) m h p) (T : LinSystem k (Fin g) n q h)

/-- A system for the product of two matrix outputs. -/
def joinSys [DecidableEq h] : LinSystem k (Fin g) (m ⊕ (h ⊕ n)) q p where
  Q₀ := fromBlocks S.Q₀ (fromCols (-S.B) 0) 0 (fromBlocks 1 (-T.C) 0 T.Q₀)
  Qℓ l := fromBlocks (S.Qℓ l) 0 0 (fromBlocks 0 0 0 (T.Qℓ l))
  B := fromRows 0 (fromRows 0 T.B)
  C := fromCols S.C 0

variable (a : Fin g → ℤ)

/-- The constant and signed parts give the block triangular joined square. -/
theorem joinSys_square [DecidableEq h] :
    (joinSys S T).square a = fromBlocks (S.square a) (fromCols (-S.inMat a) 0) 0
      (fromBlocks 1 (-T.outMat a) 0 (T.square a)) := by
  ext (i | i | i) (j | j | j) <;>
    simp [joinSys, LinSystem.square, LinSystem.inMat, LinSystem.outMat, affMat, affSeries,
      Matrix.one_apply, apply_ite (algebraMap k (SeriesField k (Fin g) a))]

/-- The input map of the joined square. -/
theorem joinSys_inMat [DecidableEq h] :
    (joinSys S T).inMat a = fromRows 0 (fromRows 0 (T.inMat a)) := by
  ext (i | i | i) j <;> simp [joinSys, LinSystem.inMat]

/-- The output map of the joined square. -/
theorem joinSys_outMat [DecidableEq h] : (joinSys S T).outMat a = fromCols (S.outMat a) 0 := by
  ext i (j | j) <;> simp [joinSys, LinSystem.outMat]

variable [Fintype m] [DecidableEq m] [Fintype h] [DecidableEq h] [Fintype n] [DecidableEq n]

/-- The inverse square of the joined system. -/
noncomputable def joinInv (S' : Matrix m m (SeriesField k (Fin g) a))
    (T' : Matrix n n (SeriesField k (Fin g) a)) :
    Matrix (m ⊕ (h ⊕ n)) (m ⊕ (h ⊕ n)) (SeriesField k (Fin g) a) :=
  let R := fromBlocks (1 : Matrix h h _) (T.outMat a * T') 0 T'
  fromBlocks S' (S' * (fromCols (S.inMat a) 0 * R)) 0 R

private theorem connector_inv {T' : Matrix n n (SeriesField k (Fin g) a)}
    (h₁ : T.square a * T' = 1) (h₂ : T' * T.square a = 1) :
    fromBlocks (1 : Matrix h h _) (-T.outMat a) 0 (T.square a) *
        fromBlocks (1 : Matrix h h _) (T.outMat a * T') 0 T' = 1 ∧
      fromBlocks (1 : Matrix h h _) (T.outMat a * T') 0 T' *
        fromBlocks (1 : Matrix h h _) (-T.outMat a) 0 (T.square a) = 1 := by
  constructor
  · simp [fromBlocks_multiply, h₁, fromBlocks_one]
  · simp [fromBlocks_multiply, h₂, Matrix.mul_assoc, fromBlocks_one]

/-- The joined inverse is two-sided when the two input inverses are two-sided. -/
theorem joinInv_spec {S' : Matrix m m (SeriesField k (Fin g) a)}
    {T' : Matrix n n (SeriesField k (Fin g) a)}
    (hS₁ : S.square a * S' = 1) (hS₂ : S' * S.square a = 1)
    (hT₁ : T.square a * T' = 1) (hT₂ : T' * T.square a = 1) :
    (joinSys S T).square a * joinInv S T a S' T' = 1 ∧
      joinInv S T a S' T' * (joinSys S T).square a = 1 := by
  obtain ⟨h₁, h₂⟩ := connector_inv T a hT₁ hT₂
  have hn : fromCols (- S.inMat a) (0 : Matrix m n (SeriesField k (Fin g) a)) =
      - fromCols (S.inMat a) 0 := by ext i (j | j) <;> simp
  rw [joinSys_square, hn]
  dsimp only [joinInv]
  constructor
  · simp only [fromBlocks_multiply, ← Matrix.mul_assoc, h₁, hS₁, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.neg_mul, add_neg_cancel,
      fromBlocks_one]
  · simp only [fromBlocks_multiply, Matrix.mul_assoc, h₂, hS₂, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, neg_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, neg_add_cancel,
      fromBlocks_one]

omit [DecidableEq m] [DecidableEq n] in
/-- The output of the joined system is the product of the input outputs. -/
theorem joinSys_value (S' : Matrix m m (SeriesField k (Fin g) a))
    (T' : Matrix n n (SeriesField k (Fin g) a)) :
    (joinSys S T).outMat a * joinInv S T a S' T' * (joinSys S T).inMat a =
      (S.outMat a * S' * S.inMat a) * (T.outMat a * T' * T.inMat a) := by
  have hfirst : (fromCols (S.inMat a) (0 : Matrix m n (SeriesField k (Fin g) a))) *
      fromBlocks (1 : Matrix h h _) (T.outMat a * T') 0 T' =
      fromCols (S.inMat a) (S.inMat a * (T.outMat a * T')) := by
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hout {D : Matrix m (h ⊕ n) (SeriesField k (Fin g) a)}
      {V : Matrix (h ⊕ n) (h ⊕ n) (SeriesField k (Fin g) a)} :
      (fromCols (S.outMat a) 0) * fromBlocks S' D 0 V =
        fromCols (S.outMat a * S') (S.outMat a * D) := by
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hsecond {D : Matrix m h (SeriesField k (Fin g) a)}
      {E : Matrix m n (SeriesField k (Fin g) a)} :
      (S.outMat a * (S' * fromCols D E)) = fromCols (S.outMat a * (S' * D))
        (S.outMat a * (S' * E)) := by
    ext i (j | j) <;> simp [Matrix.mul_apply]
  rw [joinSys_outMat, joinSys_inMat, joinInv]
  dsimp only
  rw [hfirst, hout, hsecond]
  have he : fromCols (S.outMat a * S') (fromCols (S.outMat a * (S' * S.inMat a))
      (S.outMat a * (S' * (S.inMat a * (T.outMat a * T'))))) *
      fromRows 0 (fromRows 0 (T.inMat a)) =
      S.outMat a * (S' * (S.inMat a * (T.outMat a * T'))) * T.inMat a := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [he]
  simp only [Matrix.mul_assoc]

end Counting.LeadingCode
