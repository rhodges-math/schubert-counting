module

public import SchubertCounting.Paper.CountingOrderInterpRankCallback
public import SchubertCounting.FPFields.WorkingField

/-! # The binary input field in the tabular rank routine -/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPFields FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

/-- The initial multiplication table represents the binary prime field. -/
def sampleBinaryTable (_ : List Bool) : List Bool := primeTable 2

/-- The constant binary multiplication table is polynomial-time. -/
theorem sampleBinaryTable_FP : sampleBinaryTable ∈ FP := constFn_mem_FP _

/-- The binary field has positive dimension one over itself. -/
theorem sampleBinaryDim_pos (_ : List Bool) : 0 < 1 := Nat.zero_lt_one

/-- The input binary field uses the same two-bit words as the tabular rank backend. -/
noncomputable abbrev sampleBinaryTableField : FieldCode :=
  robCode TabRankShape.rankPrime (fun _ => 1) sampleBinaryTable sampleBinaryDim_pos
    (UnaryFn.const 2) (UnaryFn.const 1) sampleBinaryTable_FP

/-- The constant binary multiplication table is valid. -/
theorem sampleBinaryTable_valid (z : List Bool) :
    ValidTab (TabRankShape.rankPrime z) 1 (sampleBinaryTable z) :=
  primeTable_valid

/-- Relate the package's binary input field to its one-dimensional tabular copy. -/
noncomputable def sampleBinaryTableEmbed (z : List Bool) :
    ZMod 2 →+* sampleBinaryTableField.K z := by
  letI : Algebra (ZMod 2) (sampleBinaryTableField.K z) := by
    change Algebra (ZMod (TabRankShape.rankPrime z))
      (GaloisField (TabRankShape.rankPrime z)
        (robDeg TabRankShape.rankPrime (fun _ => 1) sampleBinaryTable z))
    infer_instance
  exact algebraMap _ _

/-- The two binary encoders agree after embedding the ground field. -/
theorem sampleBinaryTableEncode (z : List Bool) (a : ZMod 2) :
    sampleBinaryTableField.enc z (sampleBinaryTableEmbed z a) = ucode 2 a.val := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl
  · rw [map_zero, ← sampleBinaryTableField.zero_eq]
    rfl
  · rw [map_one, ← sampleBinaryTableField.one_eq]
    rfl

variable {G H : List Bool → ℕ} (hG : UnaryFn G) (hH : UnaryFn H)

/-- The packed rank callback at the binary base field. -/
noncomputable def sampleBinaryRankCallback : List Bool → List Bool → ℕ → ℕ → ℕ → ℕ :=
  samplePackedRankCallback sampleBinaryDim_pos (UnaryFn.const 1) sampleBinaryTable_FP hG hH

end Counting.FPNormRank
