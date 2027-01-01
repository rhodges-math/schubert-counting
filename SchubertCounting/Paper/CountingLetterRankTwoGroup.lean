module

public import SchubertCounting.Paper.CountingLetterRankRationalOrder
public import SchubertCounting.Paper.CountingRankEvalRank

/-! # Specialization in two groups

The second-group pencil has coefficients in the Laurent series on the first
group. Substituting second-group matrices leaves an affine first-group pencil.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k ι κ m n : Type*} [Field k] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]

/-- The Laurent evaluation on both successive groups of free letters. -/
def twoGroupPencilLaur (C : Option (ι ⊕ κ) → Matrix m n (Laur k)) :
    Matrix m n (Laur (TwoGroupField k ι κ)) :=
  evalDivisionPencil (mapL TwoGroupField.const) C (fun i => MNSeries.C (TwoGroupField.letter i))

/-- Regard the entire first-group part as the constant coefficient for the second group. -/
def secondGroupLaurCoeffs (C : Option (ι ⊕ κ) → Matrix m n (Laur k)) :
    Option κ → Matrix m n (Laur (FreeExtension k ι))
  | none => rationalLetterPencilLaur (fun i => C (i.map Sum.inl))
  | some j => (C (some (Sum.inr j))).map (mapL FreeExtension.coeffIncl)

/-- The two-group evaluation is evaluation of the pencil in the second group. -/
theorem twoGroupPencilLaur_eq_second (C : Option (ι ⊕ κ) → Matrix m n (Laur k)) :
    twoGroupPencilLaur C = rationalLetterPencilLaur (secondGroupLaurCoeffs C) := by
  let E := FreeExtension k ι
  let S := TwoGroupField k ι κ
  let α : Laur k →+* Laur E := mapL FreeExtension.coeffIncl
  let β : Laur E →+* Laur S := mapL FreeExtension.coeffIncl
  let γ : Laur k →+* Laur S := mapL TwoGroupField.const
  refine Matrix.ext fun p q => ?_
  change (γ (C none p q) + ∑ j : ι ⊕ κ, γ (C (some j) p q) * MNSeries.C
    (TwoGroupField.letter j)) =
      β (α (C none p q) + ∑ i : ι,
        α (C (some (Sum.inl i)) p q) * MNSeries.C (FreeExtension.letter i)) +
        ∑ j : κ, β (α (C (some (Sum.inr j)) p q)) *
          MNSeries.C (FreeExtension.letter j)
  have hγ (x : Laur k) : β (α x) = γ x := rfl
  have h₁ (i : ι) : β (MNSeries.C (FreeExtension.letter (E := k) i)) =
      MNSeries.C (TwoGroupField.firstLetter (κ := κ) i) := mapL_C _
  rw [Fintype.sum_sum_type, β.map_add, map_sum β]
  simp only [β.map_mul, hγ, h₁, add_assoc]
  rfl

private theorem mapL_id_apply {D : Type*} [DivisionRing D] (x : Laur D) :
    mapL (RingHom.id D) x = x := laur_ext fun _ => rfl

variable {a b : ℕ}

/-- The first-group Laurent coefficients after a second-group substitution. -/
def firstGroupCoeffsAt (C : Option (ι ⊕ κ) → Matrix m n (Laur k))
    (Y : κ → Matrix (Fin b) (Fin b) k) : Option ι → Matrix (m × Fin b) (n × Fin b) (Laur k)
  | none => letterTensorLaur (RingHom.id k) (fun j : Option κ => C (j.map Sum.inr)) (optLetter Y)
  | some i => fun p q => C (some (Sum.inl i)) p.1 q.1 *
      MNSeries.C ((1 : Matrix (Fin b) (Fin b) k) p.2 q.2)

omit [LinearOrder κ] [WellFoundedLT κ] in
/-- A second-group specialization leaves precisely the substituted affine pencil in the first
group. -/
theorem rationalLetterPencilLaur_firstGroupAt (C : Option (ι ⊕ κ) → Matrix m n (Laur k))
    (Y : κ → Matrix (Fin b) (Fin b) k) :
    rationalLetterPencilLaur (firstGroupCoeffsAt C Y) =
      letterTensorLaur (RingHom.id (FreeExtension k ι)) (secondGroupLaurCoeffs C)
        (fun j => (optLetter Y j).map FreeExtension.coeffIncl) := by
  refine Matrix.ext fun p q => ?_
  simp only [rationalLetterPencilLaur, firstGroupCoeffsAt, letterTensorLaur,
    divisionPencilTensor, evalDivisionPencil, Fintype.sum_option, Matrix.map_apply,
    secondGroupLaurCoeffs, Option.map_none, Option.map_some, map_add, map_sum, map_mul,
    mapL_id_apply, mapL_C, optLetter, Option.elim]
  by_cases he : p.2 = q.2
  · simp only [Matrix.one_apply, he, ite_true, map_one, mul_one]
    abel
  · simp [he]

/-- Tensor substitution with a factor for each group. The last group acts on the middle index. -/
def twoGroupTensorLaur (C : Option (ι ⊕ κ) → Matrix m n (Laur k))
    (X : ι → Matrix (Fin a) (Fin a) k) (Y : κ → Matrix (Fin b) (Fin b) k) :
    Matrix ((m × Fin b) × Fin a) ((n × Fin b) × Fin a) (Laur k) :=
  letterTensorLaur (RingHom.id k) (firstGroupCoeffsAt C Y) (optLetter X)

end

end Counting
