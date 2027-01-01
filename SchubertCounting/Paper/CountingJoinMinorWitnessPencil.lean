module

public import SchubertCounting.Paper.CountingJoinMinorIntegral

/-! # A finite affine system for the coordinates in the chosen minor -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D m n r : Type*} [DivisionRing D]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- The equations for the defining solve, the target solve, and their common projected value. -/
def minorWitnessSquare (J : Matrix m m D) (A : Matrix n n D)
    (V : Matrix m r D) (R : Matrix r m D) (S : Matrix r n D) :
    Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) D :=
  fromBlocks (fromBlocks J 0 0 A)
    (Matrix.of fun i j => Sum.elim (fun u => -V u j) (fun _ => 0) i)
    (Matrix.of fun i j => Sum.elim (R i) (fun u => -S i u) j) 0

omit [DecidableEq m] [DecidableEq n] [DecidableEq r] in
private theorem minorWitnessSquare_mulVec (J : Matrix m m D) (A : Matrix n n D)
    (V : Matrix m r D) (R : Matrix r m D) (S : Matrix r n D)
    (x : m → D) (y : n → D) (z : r → D) :
    minorWitnessSquare J A V R S *ᵥ Sum.elim (Sum.elim x y) z =
      Sum.elim (Sum.elim (J *ᵥ x - V *ᵥ z) (A *ᵥ y)) (R *ᵥ x - S *ᵥ y) := by
  funext i
  rcases i with (i | i) | i <;>
    simp [minorWitnessSquare, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Finset.sum_neg_distrib,
      sub_eq_add_neg]

/-- The bordered inverse witness system is full whenever the chosen minor is full. -/
theorem isUnit_minorWitnessSquare (J : (Matrix m m D)ˣ) (A : (Matrix n n D)ˣ)
    (V : Matrix m r D) (R : Matrix r m D) (S : Matrix r n D)
    (H : (Matrix r r D)ˣ) (hH : H.val = R * (J⁻¹).val * V) :
    IsUnit (minorWitnessSquare J.val A.val V R S) := by
  apply (isUnit_iff_mulVec_eq_zero _).mpr
  intro u hu
  let x := fun i : m => u (.inl (.inl i))
  let y := fun i : n => u (.inl (.inr i))
  let z := fun i : r => u (.inr i)
  have he : Sum.elim (Sum.elim x y) z = u := by
    funext i
    rcases i with (i | i) | i <;> rfl
  have hTriple := (minorWitnessSquare_mulVec J.val A.val V R S x y z).symm
  rw [he, hu] at hTriple
  have h₁ : J.val *ᵥ x - V *ᵥ z = 0 := funext fun i => congrFun hTriple (.inl (.inl i))
  have h₂ : A.val *ᵥ y = 0 := funext fun i => congrFun hTriple (.inl (.inr i))
  have h₃ : R *ᵥ x - S *ᵥ y = 0 := funext fun i => congrFun hTriple (.inr i)
  have hy : y = 0 := (isUnit_iff_mulVec_eq_zero A.val).mp A.isUnit y h₂
  have hx₀ := congrArg (fun v => (J⁻¹).val *ᵥ v) (sub_eq_zero.mp h₁)
  rw [Matrix.mulVec_mulVec, J.inv_mul, Matrix.one_mulVec] at hx₀
  have hz₀ : H.val *ᵥ z = 0 := by
    rw [hy, Matrix.mulVec_zero, sub_zero, hx₀, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← hH] at h₃
    exact h₃
  have hz : z = 0 := (isUnit_iff_mulVec_eq_zero H.val).mp H.isUnit z hz₀
  have hx : x = 0 := by simp [hx₀, hz]
  rw [← he, hx, hy, hz]
  funext i
  rcases i with (i | i) | i <;> rfl

/-- The output of the bordered inverse system gives the coordinates obtained by solving
in the same selected minor. -/
theorem minorWitnessSquare_output (J : (Matrix m m D)ˣ) (A : (Matrix n n D)ˣ)
    (V : Matrix m r D) (R : Matrix r m D) (S : Matrix r n D)
    (H : (Matrix r r D)ˣ) (hH : H.val = R * (J⁻¹).val * V)
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) D)ˣ)
    (hB : B.val = minorWitnessSquare J.val A.val V R S) (v : n → D) :
    (fun i : r => ((B⁻¹).val *ᵥ Sum.elim (Sum.elim (0 : m → D) v) 0) (.inr i)) =
      (H⁻¹).val *ᵥ (S *ᵥ ((A⁻¹).val *ᵥ v)) := by
  let y := (A⁻¹).val *ᵥ v
  let z := (H⁻¹).val *ᵥ (S *ᵥ y)
  let x := (J⁻¹).val *ᵥ (V *ᵥ z)
  let w := Sum.elim (Sum.elim x y) z
  have h₁ : J.val *ᵥ x - V *ᵥ z = 0 := by
    change J.val *ᵥ ((J⁻¹).val *ᵥ (V *ᵥ z)) - V *ᵥ z = 0
    rw [Matrix.mulVec_mulVec, J.mul_inv, Matrix.one_mulVec, sub_self]
  have h₂ : A.val *ᵥ y = v := by
    change A.val *ᵥ ((A⁻¹).val *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, A.mul_inv, Matrix.one_mulVec]
  have h₃ : R *ᵥ x - S *ᵥ y = 0 := by
    change R *ᵥ ((J⁻¹).val *ᵥ (V *ᵥ z)) - S *ᵥ y = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hH]
    change H.val *ᵥ ((H⁻¹).val *ᵥ (S *ᵥ y)) - S *ᵥ y = 0
    rw [Matrix.mulVec_mulVec, H.mul_inv, Matrix.one_mulVec, sub_self]
  have hw : B.val *ᵥ w = Sum.elim (Sum.elim (0 : m → D) v) 0 := by
    rw [hB, minorWitnessSquare_mulVec, h₁, h₂, h₃]
  have heq := congrArg (fun u => (B⁻¹).val *ᵥ u) hw
  rw [Matrix.mulVec_mulVec, B.inv_mul, Matrix.one_mulVec] at heq
  rw [← heq]
  rfl

end Counting.FixedJoin
