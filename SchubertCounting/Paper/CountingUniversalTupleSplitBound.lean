module

public import SchubertCounting.Paper.CountingUniversalTupleSplit
public import SchubertCounting.Paper.CountingCyclicSplitFraction
public import SchubertCounting.Paper.CountingLetterRankFlatRank

/-! # A shrinking subspace forces singularity in the ordinary split model -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields CentralMultivar GaussSeries MvPolynomial

variable {D F J : Type*} [DivisionRing D] [Field F] [Fintype J] [DecidableEq J] {l h a : ℕ}

/-- The index set `Fin l × Fin h × Fin h` of the generic variables, one for each letter and
each matrix entry. -/
abbrev FoldedGenVars (l h : ℕ) := Fin l × Fin h × Fin h

private noncomputable def foldedFracCoeffs :
    D →+* Frac D (FoldedGenVars l h) := ofPoly.comp AddMonoidAlgebra.singleZeroRingHom

private noncomputable def foldedFracLetters :
    Fin l → Matrix (Fin h) (Fin h) (Frac D (FoldedGenVars l h)) :=
  fun f p q => ofPoly (AddMonoidAlgebra.single (Finsupp.single (f, p, q) 1) 1)

private theorem foldedFrac_commutes (f : Option (Fin l)) (p q : Fin h) (x : D) :
    Commute (optLetter foldedFracLetters f p q) (foldedFracCoeffs x) := by
  cases f with
  | none =>
    rw [optLetter, Option.elim_none, Matrix.one_apply]
    split_ifs
    · exact Commute.one_left _
    · exact Commute.zero_left _
  | some f =>
    change ofPoly (AddMonoidAlgebra.single (Finsupp.single (f, p, q) 1) 1) *
        ofPoly (AddMonoidAlgebra.single 0 x) =
      ofPoly (AddMonoidAlgebra.single 0 x) *
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (f, p, q) 1) 1)
    simp only [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, zero_add, one_mul, mul_one]

section Split

variable [o : LinearOrder (FoldedGenVars l h)] [@WellFoundedLT (FoldedGenVars l h) o.toLT]

private theorem foldedFrac_split_const (ρ : D →+* Matrix J J F) (x : D) (i j : J) :
    splitCentralFraction ρ (foldedFracCoeffs (l := l) (h := h) x) i j =
      algebraMap F (GenSecond F (Fin l) h) (ρ x i j) := by
  change splitCentralFraction ρ (ofPoly (AddMonoidAlgebra.single 0 x)) i j = _
  rw [splitCentralFraction_ofPoly, splitCentralPolynomial, RingHom.comp_apply,
    RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      AddMonoidAlgebra.mapRingHom_single,
    OrderPrice.splitTensorPolynomial_single, MvPolynomial.monomial_zero',
    IsScalarTower.algebraMap_apply F (MvPolynomial (FoldedGenVars l h) F),
      MvPolynomial.algebraMap_eq]

private theorem foldedFrac_split_letter (ρ : D →+* Matrix J J F) (f : Option (Fin l))
    (p q : Fin h) :
    splitCentralFraction ρ (optLetter (foldedFracLetters (D := D)) f p q) =
      Matrix.scalar J (optLetter (genMatrix F l h) f p q) := by
  cases f with
  | none =>
    simp only [optLetter, Option.elim_none, Matrix.one_apply]
    split_ifs <;> simp
  | some f =>
    refine Matrix.ext fun i j => ?_
    change splitCentralFraction ρ (ofPoly
      (AddMonoidAlgebra.single (Finsupp.single (f, p, q) 1) (1 : D))) i j = _
    rw [splitCentralFraction_ofPoly, splitCentralPolynomial, RingHom.comp_apply,
      RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      AddMonoidAlgebra.mapRingHom_single, OrderPrice.splitTensorPolynomial_single, map_one]
    by_cases he : i = j
    · simp [he, optLetter, genMatrix, MvPolynomial.X, Matrix.one_apply]
    · simp [he, optLetter]

private theorem foldedSplitFrac_tensor (ρ : D →+* Matrix J J F)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) D) :
    (flatMat ((divisionPencilTensor foldedFracCoeffs C (optLetter foldedFracLetters)).map
      (splitCentralFraction (ι := FoldedGenVars l h) ρ))).submatrix
      (fun p : (Fin a × J) × Fin h => ((p.1.1, p.2), p.1.2))
      (fun p : (Fin a × J) × Fin h => ((p.1.1, p.2), p.1.2)) =
      flatMat (evalPencilR (fun f => FixedJoin.splitCoeffs ρ (C f)) (genMatrix F l h)) := by
  refine Matrix.ext fun ⟨⟨p, i⟩, v⟩ ⟨⟨q, j⟩, w⟩ => ?_
  change (splitCentralFraction ρ (∑ f, foldedFracCoeffs (C f p q) *
    optLetter foldedFracLetters f v w)) i j =
      flatMat (evalPencilR (fun f => FixedJoin.splitCoeffs ρ (C f)) (genMatrix F l h))
        ((p, i), v) ((q, j), w)
  rw [map_sum, Matrix.sum_apply, Fintype.sum_option]
  simp_rw [map_mul, foldedFrac_split_letter, Matrix.scalar_apply, Matrix.mul_diagonal,
    foldedFrac_split_const]
  simp only [flatMat, evalPencilR, Matrix.algebraMap_eq_diagonal, FixedJoin.splitCoeffs,
    Matrix.map_apply]
  by_cases hv : v = w <;> simp [optLetter, hv, Matrix.sum_apply, Matrix.diagonal_mul,
    Pi.algebraMap_apply]

end Split

/-- A shrinking right space forces every positive-size ordinary generic split tensor
of the pencil to be singular. -/
theorem foldedSplit_generic_singular_of_shrink [Nonempty J] (ρ : D →+* Matrix J J F)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) D)
    (U : Submodule Dᵐᵒᵖ (Fin a → D)) (hU : finrank Dᵐᵒᵖ (imgSum C U) < finrank Dᵐᵒᵖ U)
    (hh : 0 < h) :
    ¬ IsUnit
      (flatMat (evalPencilR (fun f => FixedJoin.splitCoeffs ρ (C f)) (genMatrix F l h))) := by
  classical
  let ν := FoldedGenVars l h
  let o : LinearOrder ν := LinearOrder.lift' (Fintype.equivFin ν) (Fintype.equivFin ν).injective
  let _ : @WellFoundedLT ν o.toLT :=
    @Finite.to_wellFoundedLT ν inferInstance o.toPartialOrder.toPreorder
  let B : Matrix (Fin a × Fin h) (Fin a × Fin h) (Frac D ν) :=
    divisionPencilTensor foldedFracCoeffs C (optLetter foldedFracLetters)
  let e : ((Fin a × J) × Fin h) ≃ ((Fin a × Fin h) × J) :=
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun q => ((q.1.1, q.2), q.1.2),
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  have he : (flatMat (B.map (splitCentralFraction ρ))).submatrix e e =
      flatMat (evalPencilR (fun f => FixedJoin.splitCoeffs ρ (C f)) (genMatrix F l h)) :=
    foldedSplitFrac_tensor ρ C
  have hRank :=
    divisionPencilTensor_rank_bound (h := h) foldedFracCoeffs C (optLetter foldedFracLetters)
    foldedFrac_commutes U
  change (rightRank B : ℤ) ≤ (a - defect C U) * h at hRank
  have hDefect : 0 < defect C U := by
    unfold defect
    exact sub_pos.mpr (by exact_mod_cast hU)
  have hh' : 0 < (h : ℤ) := by exact_mod_cast hh
  have hltZ : (rightRank B : ℤ) < (a : ℤ) * h := by
    nlinarith only [hRank, mul_pos hDefect hh']
  have hlt : rightRank B < a * h := by exact_mod_cast hltZ
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt (Fintype.card_pos (α := J))
  intro hu
  rw [← he] at hu
  have hFlat : IsUnit (flatMat (B.map (splitCentralFraction ρ))) :=
    (MulEquiv.isUnit_map (Matrix.reindexRingEquiv (GenSecond F (Fin l) h) e.symm)).mp hu
  have hDim := card_le_rightRank_of_ker _ ((isUnit_iff_mulVec_eq_zero _).mp hFlat)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    rightRank_flatMat_map_eq] at hDim
  exact hlt'.not_ge hDim

end Counting
