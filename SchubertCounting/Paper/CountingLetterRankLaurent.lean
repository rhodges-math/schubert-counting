module

public import SchubertCounting.SkewFields.LetterRankOuter
public import SchubertCounting.Paper.CountingRankLatBasic

/-! # Laurent pencils in the last group of letters

A change of bases over the coefficient Laurent division ring changes every
coefficient matrix of the pencil. Integral coefficient matrices give an integral
pencil whose reduction is the pencil of the reductions.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

private theorem divisionPencil_as_sum {E S ι m n : Type*} [DivisionRing E] [DivisionRing S]
    [Fintype ι] [Fintype n] [DecidableEq n] (φ : E →+* S) (C : Option ι → Matrix m n E)
    (X : ι → S) :
    evalDivisionPencil φ C X =
      (C none).map φ + ∑ i, (C (some i)).map φ * diagonal (fun _ : n => X i) := by
  ext p q
  simp only [evalDivisionPencil, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, mul_diagonal]

/-- Coefficient base changes commute with evaluation at letters central over the coefficients. -/
theorem evalDivisionPencil_change {E S ι m n : Type*} [DivisionRing E] [DivisionRing S]
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n] (φ : E →+* S)
    (C : Option ι → Matrix m n E) (X : ι → S) (hX : ∀ i c, Commute (X i) (φ c))
    (P : Matrix m m E) (Q : Matrix n n E) :
    evalDivisionPencil φ (fun i => P * C i * Q) X =
      P.map φ * evalDivisionPencil φ C X * Q.map φ := by
  simp only [divisionPencil_as_sum, Matrix.map_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomm : diagonal (fun _ : n => X i) * Q.map φ =
      Q.map φ * diagonal (fun _ : n => X i) := by
    ext p q
    rw [diagonal_mul, mul_diagonal, Matrix.map_apply]
    exact (hX i (Q p q)).eq
  rw [hcomm]

variable {E ι : Type*} [DivisionRing E] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

/-- Evaluate a pencil on the last group, with Laurent coefficients outside the group series. -/
def letterPencilLaur {m n : Type*} (C : Option ι → Matrix m n (Laur E)) :
    Matrix m n (Laur (MNSeries (CostGroup ι 0) E)) :=
  evalDivisionPencil (mapL MNSeries.C) C (fun i => MNSeries.C (magnusLetter i))

omit [Fintype ι] in
/-- A last-group letter commutes with Laurent coefficients. -/
theorem laurLetter_commute (i : ι) (f : Laur E) :
    Commute (MNSeries.C (magnusLetter (E := E) i) : Laur (MNSeries (CostGroup ι 0) E))
      (mapL MNSeries.C f) :=
  ((LetterCoefficients.costSeries (0 : ι → ℤ)).outer (H := Multiplicative ℤ)).commute i f

/-- Changing the coefficient bases commutes with evaluating the last-group Laurent pencil. -/
theorem letterPencilLaur_change {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Option ι → Matrix m n (Laur E)) (P : Matrix m m (Laur E)) (Q : Matrix n n (Laur E)) :
    letterPencilLaur (fun i => P * C i * Q) =
      P.map (mapL MNSeries.C) * letterPencilLaur C * Q.map (mapL MNSeries.C) :=
  evalDivisionPencil_change _ C _ laurLetter_commute P Q

/-- A last-group Laurent pencil with integral coefficients is integral. -/
theorem isIntMat_letterPencilLaur {m n : Type*} (C : Option ι → Matrix m n (Laur E))
    (hC : ∀ i, IsIntMat (C i)) : IsIntMat (letterPencilLaur C) := by
  intro i j
  change IsIntL (mapL MNSeries.C (C none i j) +
    ∑ l, mapL MNSeries.C (C (some l) i j) * MNSeries.C (magnusLetter l))
  exact isIntL_add (isIntL_mapL (hC none i j))
    (isIntL_sum Finset.univ fun l _ =>
      isIntL_mul (isIntL_mapL (hC (some l) i j)) (isIntL_C _))

/-- The reduction of an integral last-group Laurent pencil is the pencil of the reductions. -/
theorem redMat_letterPencilLaur {m n : Type*} (C : Option ι → Matrix m n (Laur E))
    (hC : ∀ i, IsIntMat (C i)) :
    redMat (letterPencilLaur C) =
      evalDivisionPencil MNSeries.C (fun i => redMat (C i)) magnusLetter := by
  apply Matrix.ext
  intro i j
  simp only [redMat, letterPencilLaur, evalDivisionPencil, Matrix.map_apply, redL_add, redL_sum,
    redL_mapL]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [redL_mul (isIntL_mapL (hC (some l) i j)) (isIntL_C _), redL_mapL, redL_C]

end

end Counting
