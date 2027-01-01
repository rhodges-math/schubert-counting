module

public import SchubertCounting.Paper.CountingLetterRankTabAffine
public import SchubertCounting.Paper.CountingFPLeadingDomainCodeRank

/-! # Rank input for an unweighted two-group pencil

The constant coefficient for the last group contains the earlier affine part.
Each other coefficient has only a scalar constant part. The same triangular
system encodes all these matrices.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k : Type} [Field k] {n g r : ℕ}

/-- First-group affine coefficient matrices for one last-group coefficient. -/
def lastGroupCoeffAffine (B : Option (Fin g ⊕ Fin r) → Matrix (Fin n) (Fin n) k) :
    Option (Fin r) → Option (Fin g) → Matrix (Fin n) (Fin n) k
  | none, i => B (i.map Sum.inl)
  | some j, none => B (some (Sum.inr j))
  | some _, some _ => 0

/-- Last-group coefficients represented in the earlier division ring. -/
def lastGroupCoeffSkew (B : Option (Fin g ⊕ Fin r) → Matrix (Fin n) (Fin n) k) :
    Option (Fin r) → Matrix (Fin n) (Fin n) (FreeExtension k (Fin g)) :=
  fun j =>
    evalDivisionPencil FreeExtension.coeffIncl (lastGroupCoeffAffine B j) FreeExtension.letter

/-- The numerical rank input describes the same two-group affine pencil as direct evaluation. -/
theorem evalDivisionPencil_twoGroup_eq (B : Option (Fin g ⊕ Fin r) → Matrix (Fin n) (Fin n) k) :
    evalDivisionPencil TwoGroupField.const B TwoGroupField.letter =
      evalDivisionPencil FreeExtension.coeffIncl (lastGroupCoeffSkew B)
        FreeExtension.letter := by
  let φ : k →+* FreeExtension k (Fin g) := FreeExtension.coeffIncl
  let ψ : FreeExtension k (Fin g) →+* TwoGroupField k (Fin g) (Fin r) := FreeExtension.coeffIncl
  have hconst (j : Fin r) (p q : Fin n) :
      lastGroupCoeffSkew B (some j) p q = φ (B (some (Sum.inr j)) p q) := by
    change φ (B (some (Sum.inr j)) p q) + ∑ i : Fin g, φ 0 * FreeExtension.letter i = _
    simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Matrix.ext fun p q => ?_
  change TwoGroupField.const (B none p q) +
      ∑ i : Fin g ⊕ Fin r, TwoGroupField.const (B (some i) p q) * TwoGroupField.letter i =
    ψ (φ (B none p q) + ∑ i : Fin g, φ (B (some (Sum.inl i)) p q) * FreeExtension.letter i) +
      ∑ j : Fin r, ψ (lastGroupCoeffSkew B (some j) p q) * FreeExtension.letter j
  rw [Fintype.sum_sum_type, ψ.map_add, map_sum ψ]
  simp only [ψ.map_mul, hconst, add_assoc]
  rfl

/-- The triangular coefficient system realizes the last-group coefficient at zero costs. -/
theorem lastGroupCoeff_sys (B : Option (Fin g ⊕ Fin r) → Matrix (Fin n) (Fin n) k)
    (j : Option (Fin r)) :
    let S := LeadingCode.domainRankSys (lastGroupCoeffAffine B j)
    ∃ Q : Matrix (Fin (n + n)) (Fin (n + n)) (SeriesField k (Fin g) 0),
      S.square 0 * Q = 1 ∧ Q * S.square 0 = 1 ∧
      (lastGroupCoeffSkew B j).map (FPNormRank.skewInc _ _) = S.outMat 0 * Q * S.inMat 0 := by
  obtain ⟨Q, hl, hr, hOut⟩ := LeadingCode.domainRankSys_spec (lastGroupCoeffAffine B j) 0
  refine ⟨Q, hl, hr, ?_⟩
  rw [hOut]
  change (lastGroupCoeffSkew B j).map (FreeExtension.seriesIncl (ι := Fin g)) = _
  refine Matrix.ext fun p q => ?_
  simp only [lastGroupCoeffSkew, evalDivisionPencil, evalPencil, Matrix.map_apply, map_add,
    map_sum, map_mul]
  rfl

end

namespace FPNormRank

open Complexity FPFields FPLinearAlgebra LinearProgramming LeadingCode SkewFP

variable (F : FieldCode)

/-- Pack the triangular system of each affine coefficient in the numerical rank input order. -/
def lastGroupSystemsS (z : List Bool) (X : ℕ → List Bool) (g e n : ℕ) : List Bool :=
  (List.range e).flatMap fun f => domainRankCodeS F z (X f) g n n

/-- The output code is the list of the triangular coefficient systems. -/
theorem lastGroupSystemsS_eq (z : List Bool) {g e n : ℕ}
    (B : Fin e → Option (Fin g) → Matrix (Fin n) (Fin n) (F.K z)) (X : ℕ → List Bool)
    (hX : ∀ f : Fin e, X f = domainAffineCode (B f)) :
    lastGroupSystemsS F z X g e n =
      sysListCode F z g (n + n) n (fun f => domainRankSys (B f)) := by
  unfold lastGroupSystemsS sysListCode
  rw [FPFields.flatMap_range_mul]
  refine List.flatMap_congr fun f hf => ?_
  have hf' := List.mem_range.mp hf
  rw [hX ⟨f, hf'⟩, domainRankCodeS_eq _ (le_refl n)]
  have hp : domainColumnPrefix (B ⟨f, hf'⟩) (le_refl n) = B ⟨f, hf'⟩ := by
    ext j i k
    rfl
  rw [hp]
  refine List.flatMap_congr fun u hu => ?_
  obtain ⟨h₁, h₂⟩ :=
    FieldCode.div_mod_pos (a := f) (List.mem_range.mp hu : u < sysLen g (n + n) n)
  rw [h₁, h₂, sysAt, dite_eq_left hf']

end FPNormRank

end Counting
