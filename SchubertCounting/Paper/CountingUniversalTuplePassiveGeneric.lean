module

public import SchubertCounting.Paper.CountingUniversalTupleFractionMaps
public import SchubertCounting.Paper.CountingRankEvalDomainGeneric
public import SchubertCounting.Paper.CountingUniversalTupleSplit
public import SchubertCounting.Paper.CountingUniversalTupleCyclicCoeffs
public import SchubertCounting.Paper.CountingCyclicRationalCenter

/-! # Generic passive tuples from a split coefficient basis -/

@[expose] public section

namespace Counting

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields

noncomputable section

variable {k D F : Type*} [Field k] [DivisionRing D] [Field F] {a h l bound : ℕ}

/-- The coordinates of each passive letter in a basis of split matrices. -/
abbrev FoldedPassiveVar (l h : ℕ) := Fin l × Fin h × Fin h

local notation "V" => FoldedPassiveVar l h
local notation "Poly" => MvPolynomial V F
local notation "RF" => RationalVarField F V

/-- The linear order on the passive coordinates transported from `Fin n` along an enumeration
of the coordinates. -/
@[instance_reducible] noncomputable def foldedPassiveVarOrder (l h : ℕ) :
    LinearOrder (FoldedPassiveVar l h) :=
  LinearOrder.lift' (Fintype.equivFin (FoldedPassiveVar l h))
    (Fintype.equivFin (FoldedPassiveVar l h)).injective

/-- The order on the finitely many passive coordinates is well founded. -/
theorem foldedPassiveVarWF (l h : ℕ) :
    @WellFoundedLT (FoldedPassiveVar l h) (foldedPassiveVarOrder l h).toLT :=
  @Finite.to_wellFoundedLT _ inferInstance (foldedPassiveVarOrder l h).toPartialOrder.toPreorder

attribute [local instance] foldedPassiveVarOrder foldedPassiveVarWF

/-- The split representation in the fraction field of the passive variables. -/
def foldedPassiveSplit (ρ : D →+* Matrix (Fin h) (Fin h) F) :
    Frac D V →+* Matrix (Fin h) (Fin h) RF :=
  splitCentralFraction (ι := V) ρ

/-- A passive letter with independent central entries in the given coefficient basis. -/
def foldedPassiveGeneric (b : Fin h × Fin h → D) (i : Fin l) : Frac D V :=
  ofPoly (∑ j : Fin h × Fin h, AddMonoidAlgebra.single (Finsupp.single (i, j.1, j.2) 1) (b j))

/-- The split matrix of a generic passive letter, as a polynomial in its central coordinates. -/
def foldedPassivePolynomial (ρ : D →+* Matrix (Fin h) (Fin h) F)
    (b : Fin h × Fin h → D) (i : Fin l) : Matrix (Fin h) (Fin h) Poly :=
  Matrix.of fun p q => ∑ j : Fin h × Fin h, MvPolynomial.C (ρ (b j) p q) * X (i, j.1, j.2)

/-- The split-coordinate span allows every ordinary tuple as a specialization. -/
theorem foldedPassivePolynomial_specialize (ρ : D →+* Matrix (Fin h) (Fin h) F)
    (b : Fin h × Fin h → D) (hB : ∀ A : Matrix (Fin h) (Fin h) F,
      ∃ c : Fin h × Fin h → F, A = ∑ j, c j • ρ (b j))
    (Y : Fin l → Matrix (Fin h) (Fin h) F) :
    ∃ x : V → F, ∀ i, (foldedPassivePolynomial ρ b i).map (MvPolynomial.eval x) = Y i := by
  classical
  choose c hc using fun i => hB (Y i)
  let x : V → F := fun j => c j.1 j.2
  refine ⟨x, fun i => Matrix.ext fun p q => ?_⟩
  have he := congrArg (fun A : Matrix (Fin h) (Fin h) F => A p q) (hc i)
  simpa only [foldedPassivePolynomial, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, x, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm] using he.symm

/-- Splitting in the central fraction field evaluates the split-coordinate polynomial. -/
theorem foldedPassiveGeneric_split (ρ : D →+* Matrix (Fin h) (Fin h) F)
    (b : Fin h × Fin h → D) (i : Fin l) :
    foldedPassiveSplit (l := l) ρ (foldedPassiveGeneric b i) =
      (foldedPassivePolynomial ρ b i).map (algebraMap Poly RF) := by
  refine Matrix.ext fun p q => ?_
  unfold foldedPassiveSplit foldedPassiveGeneric
  rw [splitCentralFraction_ofPoly, map_sum, Matrix.sum_apply]
  simp only [foldedPassivePolynomial, Matrix.map_apply, Matrix.of_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [splitCentralPolynomial, RingHom.comp_apply, RingHom.comp_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, AddMonoidAlgebra.mapRingHom_single, OrderPrice.splitTensorPolynomial_single]
  rw [MvPolynomial.X, C_mul_monomial, mul_one]


private theorem foldedPolynomialTensor_full_of_eval (A : Option (Fin l) → Matrix (Fin a) (Fin a) F)
    (Z : Fin l → Matrix (Fin h) (Fin h) Poly) (x : V → F)
    (hZ : IsUnit (flatMat (evalPencilR A (fun j => (Z j).map (MvPolynomial.eval x))))) :
    IsUnit (flatMat (evalPencilR A (fun j => (Z j).map (algebraMap Poly RF)))) := by
  let B := flatMat (evalPencilR A Z)
  let e := MvPolynomial.eval x
  have hE : IsUnit (B.map e) := by
    rw [map_flatMat_evalPencilR A Z e (fun x => by simp [e, MvPolynomial.algebraMap_eq])]
    exact hZ
  have hDet : B.det ≠ 0 := by
    intro hz
    have h := (Matrix.isUnit_iff_isUnit_det (B.map e)).mp hE
    change IsUnit ((e.mapMatrix B).det) at h
    rw [← RingHom.map_det, hz, map_zero] at h
    exact (isUnit_iff_ne_zero.mp h) rfl
  rw [← map_flatMat_evalPencilR A Z (algebraMap Poly RF)
    (fun x => (IsScalarTower.algebraMap_apply F Poly RF x).symm)]
  change IsUnit ((algebraMap Poly RF).mapMatrix B)
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Poly RF)).mpr hDet

private theorem foldedTensored_map_full (c : k →+* F)
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) k)
    (Y : Fin l → Matrix (Fin h) (Fin h) k)
    (hY : IsUnit (divisionPencilTensor (RingHom.id k) A (optLetter Y))) :
    IsUnit (flatMat (evalPencilR (fun i => (A i).map c) (fun i => (Y i).map c))) := by
  have hu := hY.map c.mapMatrix
  have he : (divisionPencilTensor (RingHom.id k) A (optLetter Y)).map c =
      flatMat (evalPencilR (fun i => (A i).map c) (fun i => (Y i).map c)) := by
    refine Matrix.ext fun p q => ?_
    rw [flatMat_evalPencilR_apply]
    simp only [Matrix.map_apply, divisionPencilTensor, RingHom.id_apply, map_sum, map_mul,
      Algebra.algebraMap_self]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases r with
    | none => by_cases hh : p.2 = q.2 <;> simp [optLetter, hh]
    | some r => rfl
  exact he ▸ hu

/-- A full ordinary tuple at the desired copy size certifies the passive generic cyclic basis
tuple uniformly for every ground-field pencil within the same size bound. -/
theorem foldedPassiveGeneric_preservesFullness (ρ : D →+* Matrix (Fin h) (Fin h) F)
    (c : k →+* F) (b : Fin h × Fin h → D)
    (hB : ∀ A : Matrix (Fin h) (Fin h) F,
      ∃ x : Fin h × Fin h → F, A = ∑ j, x j • ρ (b j))
    (Y : Fin l → Matrix (Fin h) (Fin h) k)
    (hY : FixedJoin.PreservesFullness (RingHom.id k) (optLetter Y) bound) :
    FixedJoin.PreservesFullness ((algebraMap F RF).comp c)
      (optLetter (fun i => foldedPassiveSplit (l := l) ρ (foldedPassiveGeneric b i))) bound := by
  intro a hA C hC
  let A : Option (Fin l) → Matrix (Fin a) (Fin a) F := fun i => (C i).map c
  let Z := foldedPassivePolynomial (l := l) ρ b
  have hYF := foldedTensored_map_full c C Y (hY hA C hC)
  obtain ⟨x, hx⟩ := foldedPassivePolynomial_specialize ρ b hB (fun j => (Y j).map c)
  have hZ : IsUnit (flatMat (evalPencilR A (fun j => (Z j).map (MvPolynomial.eval x)))) := by
    have he : (fun j => (Z j).map (MvPolynomial.eval x)) = fun j => (Y j).map c := funext hx
    rw [he]
    exact hYF
  have hu := foldedPolynomialTensor_full_of_eval A Z x hZ
  have he : flatMat (evalPencilR A (fun j => (Z j).map (algebraMap Poly RF))) =
      divisionPencilTensor ((algebraMap F RF).comp c) C
        (optLetter (fun i => foldedPassiveSplit (l := l) ρ (foldedPassiveGeneric b i))) := by
    refine Matrix.ext fun p q => ?_
    rw [flatMat_evalPencilR_apply]
    simp only [divisionPencilTensor, A, Matrix.map_apply, RingHom.comp_apply,
      foldedPassiveGeneric_split ρ b]
    rfl
  exact he ▸ hu

/-- Repeating a fixed ordinary tuple preserves its size bound for all coefficient pencils. -/
theorem foldedPassive_repeat_preservesFullness (Y : Fin l → Matrix (Fin h) (Fin h) k)
    (hY : FixedJoin.PreservesFullness (RingHom.id k) (optLetter Y) bound) (u : ℕ) :
    FixedJoin.PreservesFullness (RingHom.id k)
      (optLetter (fun i => tensorRepeat u (Y i))) bound := by
  intro a ha C hC
  exact foldedOrdinary_repeat C Y u (hY ha C hC)

section Rational

variable {m : ℕ}
local notation "W" => FoldedPassiveVar l (m + 1)
local notation "L" => Laur (RationalVarField k (Fin (m + 1)))

/-- The passive generic tuple in the rational cyclic basis, with independent central variables. -/
def foldedCyclicPassiveGeneric (k : Type*) [Field k] (m l : ℕ) (i : Fin l) :
    Frac (RationalCyclicDivision k m) (FoldedPassiveVar l (m + 1)) :=
  foldedPassiveGeneric (rationalCyclicBasisEntry k m) i

/-- A positive-size ordinary fullness certificate yields the uniform generic passive cyclic
coefficient model at the same copy size. -/
theorem foldedCyclicPassive_preservesFullness
    (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) k)
    (hY : FixedJoin.PreservesFullness (RingHom.id k) (optLetter Y) bound) :
    FixedJoin.PreservesFullness
      ((algebraMap L (RationalVarField L W)).comp (rationalSplitConst k m))
      (optLetter (fun i => foldedPassiveSplit (l := l) (rationalCyclicSplit k m)
        (foldedCyclicPassiveGeneric k m l i))) bound :=
  foldedPassiveGeneric_preservesFullness (rationalCyclicSplit k m) (rationalSplitConst k m)
    (rationalCyclicBasisEntry k m)
    (fun A => (existsUnique_rationalCyclic_splitCoords k m A).exists)
    Y hY

end Rational

end
end Counting
