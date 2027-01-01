module

public import SchubertCounting.Paper.CountingFPLeadingJoinSpec

/-! # Products in consecutive state order

Renumbering transports the joined inverse and leaves the original input and output indices
unchanged.
-/

@[expose] public section

namespace Counting.LeadingCode

open SkewFields Matrix FPNormRank

variable {K : Type} [Field K] {g m h n p q : ℕ}
  (S : LinSystem K (Fin g) (Fin m) (Fin h) (Fin p))
  (T : LinSystem K (Fin g) (Fin n) (Fin q) (Fin h)) (a : Fin g → ℤ)

/-- The inverse of the product system in consecutive state order. -/
noncomputable def joinFinInv (S' : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a))
    (T' : Matrix (Fin n) (Fin n) (SeriesField K (Fin g) a)) :
    Matrix (Fin (m + (h + n))) (Fin (m + (h + n))) (SeriesField K (Fin g) a) :=
  (joinInv S T a S' T').submatrix (joinEquiv m h n) (joinEquiv m h n)

/-- The renumbered inverse of the product system is two-sided. -/
theorem joinFinInv_spec {S' : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    {T' : Matrix (Fin n) (Fin n) (SeriesField K (Fin g) a)}
    (hS₁ : S.square a * S' = 1) (hS₂ : S' * S.square a = 1)
    (hT₁ : T.square a * T' = 1) (hT₂ : T' * T.square a = 1) :
    (joinFin S T).square a * joinFinInv S T a S' T' = 1 ∧
      joinFinInv S T a S' T' * (joinFin S T).square a = 1 := by
  obtain ⟨h₁, h₂⟩ := joinInv_spec S T a hS₁ hS₂ hT₁ hT₂
  rw [joinFin, square_reixSys, joinFinInv, submatrix_mul_equiv, submatrix_mul_equiv, h₁, h₂,
    submatrix_one_equiv]
  exact ⟨rfl, rfl⟩

/-- The output in consecutive state order is the product of the two outputs. -/
theorem joinFin_value (S' : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a))
    (T' : Matrix (Fin n) (Fin n) (SeriesField K (Fin g) a)) :
    (joinFin S T).outMat a * joinFinInv S T a S' T' * (joinFin S T).inMat a =
      (S.outMat a * S' * S.inMat a) * (T.outMat a * T' * T.inMat a) := by
  rw [joinFin, outMat_reixSys, inMat_reixSys, joinFinInv, submatrix_mul_equiv,
    submatrix_mul_equiv]
  exact joinSys_value S T a S' T'

end Counting.LeadingCode
