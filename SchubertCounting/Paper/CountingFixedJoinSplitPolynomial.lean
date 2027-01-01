module

public import SchubertCounting.Paper.CountingFixedJoinSplitOrder
public import SchubertCounting.Paper.CountingFixedJoinBitBound
public import SchubertCounting.Paper.CountingFixedJoinLaurentModel
public import SchubertCounting.Paper.CountingFixedJoinGaussEval
public import SchubertCounting.Paper.CountingDigitsReturn

/-! # The ordinary affine polynomial of a generic split tensor pencil -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MvPolynomial SkewFields

variable {D k J ι : Type*} [DivisionRing D] [Field k] [Fintype J] [DecidableEq J]
  [Fintype ι] {h : ℕ}

local notation "σ" => ι × Fin h × Fin h
local notation "L" => FractionRing (MvPolynomial σ k)
local notation "alg" => (algebraMap k L)
local notation "palg" => (algebraMap (MvPolynomial σ k) L)

/-- The active letter entries are all independent over the ground split field. -/
noncomputable def splitGenericTuple : Option ι → Matrix (Fin h) (Fin h) L :=
  optLetter fun l => Matrix.of fun a b => palg (X (l, a, b))

/-- The ordinary coefficient for the affine constant term includes the identity copy matrix. -/
noncomputable def splitGenericCoeffs (ρ : D →+* Matrix J J k) {m : Type*}
    (C : Option ι → Matrix m m (Laur D)) :
    Option ι → Matrix ((m × J) × Fin h) ((m × J) × Fin h) (LaurentSeries k)
  | none => Matrix.of fun p q => if p.2 = q.2 then
      laurToHahn (laurRegularFlat ρ (C none) p.1 q.1) else 0
  | some l => Matrix.of fun p q => laurToHahn (laurRegularFlat ρ (C (some l)) p.1 q.1)

/-- The same active variable appears on all scalar coefficients in its split block. -/
def splitGenericSlot {m : Type*} (l : ι) (p q : (m × J) × Fin h) : σ :=
  (l, p.2, q.2)

/-- Enlarge the scalar entries of the split representation to the generic coefficient field. -/
noncomputable def splitGenericExtend (ρ : D →+* Matrix J J k) : D →+* Matrix J J L :=
  (algebraMap k L).mapMatrix.comp ρ

private theorem laurToHahn_C {K : Type*} [Field K] (x : K) :
    laurToHahn (MNSeries.C x) = HahnSeries.C x := by
  apply HahnSeries.ext
  funext a
  rw [coeff_laurToHahn, coeffL_C, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases ha : a = 0 <;> simp [ha]

omit [Fintype ι] in
private theorem laurToHahn_splitGenericExtend (ρ : D →+* Matrix J J k) {m : Type*}
    (A : Matrix m m (Laur D)) (i j : m × J) :
    laurToHahn (mapL (RingHom.id L)
        (laurRegularFlat (splitGenericExtend (h := h) (ι := ι) ρ) A i j)) =
      lsMap alg (laurToHahn (laurRegularFlat ρ A i j)) := by
  apply HahnSeries.ext
  funext d
  rw [coeff_laurToHahn, coeffL_mapL, coeff_laurRegularFlat, lsMap_coeff, coeff_laurToHahn,
    coeff_laurRegularFlat]
  rfl

/-- The ordinary affine polynomial evaluates to the split generic tensor. -/
theorem genericGaussEval_ordinarySplit (ρ : D →+* Matrix J J k) {m : Type*}
    (C : Option ι → Matrix m m (Laur D)) :
    (ordinaryAffine (splitGenericCoeffs ρ C) (splitGenericSlot (h := h))).map genericGaussEval =
      (splitLaurentPencil (splitGenericExtend (h := h) (ι := ι) ρ) splitGenericTuple C).map
          laurToHahn := by
  have hC (x : LaurentSeries k) : genericGaussEval (MvPolynomial.C x) =
      lsMap alg x := by rw [genericGaussEval, eval₂Hom_C]
  have hX (x : σ) : genericGaussEval (X x : MvPolynomial σ (LaurentSeries k)) =
      HahnSeries.C (palg (X x)) := by rw [genericGaussEval, eval₂Hom_X']
  refine Matrix.ext fun p q => ?_
  simp only [ordinaryAffine, Matrix.of_apply, Matrix.map_apply, map_add, map_sum, map_mul,
    hC, hX, splitLaurentPencil, letterTensorLaur, divisionPencilTensor, Fintype.sum_option,
    laurToHahn_splitGenericExtend, laurToHahn_C]
  congr 1
  · by_cases hh : p.2 = q.2
    · simp [splitGenericCoeffs, splitGenericTuple, optLetter, hh]
    · simp [splitGenericCoeffs, splitGenericTuple, optLetter, hh]

/-- The intrinsic split evaluation and its ordinary affine polynomial have the same
determinant order over the generic coefficient field. -/
theorem gaussOrder_ordinarySplit (ρ : D →+* Matrix J J k) {m : Type*} [Fintype m] [DecidableEq m]
    (C : Option ι → Matrix m m (Laur D)) :
    gaussFun (HahnSeries.addVal ℤ k) (ordinaryAffine (splitGenericCoeffs ρ C)
      (splitGenericSlot (h := h))).det =
        detOrder (splitLaurentPencil (splitGenericExtend (h := h) (ι := ι) ρ)
            splitGenericTuple C) := by
  rw [detOrder_laurToHahn, ← genericGaussEval_ordinarySplit ρ C]
  exact (addVal_genericGaussEval_det _).symm

section Bits

variable {D₀ : Type} [DivisionRing D₀]

private theorem laurRegularFlat_piScale (ρ : D₀ →+* Matrix J J k) {m : Type*}
    (A : Matrix m m (Laur D₀)) (a : ℤ) (i j : m × J) :
    laurRegularFlat ρ (piScale a A) i j = piPow a * laurRegularFlat ρ A i j := by
  apply laur_ext
  intro d
  rw [coeffL_piPow_mul, coeff_laurRegularFlat, coeff_laurRegularFlat]
  change ρ (coeffL (piPow a * A i.1 j.1) d) i.2 j.2 = _
  rw [coeffL_piPow_mul]

omit [Fintype ι] in
/-- A single coefficient digit gives exactly the ordinary split coefficient scaling. -/
theorem splitGenericCoeffs_bit (ρ : D₀ →+* Matrix J J k) {m : Type*} (b : Option ι → Bool)
    (C : Option ι → Matrix m m (Laur D₀)) :
    splitGenericCoeffs (h := h) ρ (fun i => piScale ((b i).toNat : ℤ) (C i)) =
      ordinaryBitCoeffs b (splitGenericCoeffs (h := h) ρ C) := by
  funext l
  refine Matrix.ext fun i j => ?_
  cases l with
  | none =>
    by_cases hij : i.2 = j.2
    · simp [splitGenericCoeffs, ordinaryBitCoeffs, hij, laurRegularFlat_piScale]
    · simp [splitGenericCoeffs, ordinaryBitCoeffs, hij]
  | some l =>
    simp [splitGenericCoeffs, ordinaryBitCoeffs, laurRegularFlat_piScale]

end Bits

end Counting.FixedJoin
