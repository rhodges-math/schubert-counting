module

public import SchubertCounting.Paper.CountingFixedJoinWitnessAffine

/-! # The left-witness bordered affine system -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields MulOpposite

section Dual

variable {D : Type*} [DivisionRing D] {m n r p q : Type*}

/-- The left witness feeds the target inverse into the selected minor from the left. -/
def leftMinorWitnessSquare (J : Matrix m m D) (A : Matrix n n D)
    (V : Matrix r m D) (R : Matrix m r D) (S : Matrix n r D) :
    Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) D :=
  fromBlocks (fromBlocks J 0 0 A) (fromRows R (-S)) (fromCols (-V) 0) 0

/-- The left input acts on the target states of the bordered system. -/
def leftMinorWitnessRows (W : Matrix p n D) : Matrix p ((m ⊕ n) ⊕ r) D :=
  fromCols (fromCols 0 W) 0

/-- Return the selected solution on the output columns. -/
def leftMinorWitnessRead (K : Matrix r q D) : Matrix ((m ⊕ n) ⊕ r) q D :=
  fromRows 0 K

private theorem reverseLaur_leftMinorWitnessSquare (J : Matrix m m (Laur D))
    (A : Matrix n n (Laur D))
    (V : Matrix r m (Laur D)) (R : Matrix m r (Laur D)) (S : Matrix n r (Laur D)) :
    reverseLaur (leftMinorWitnessSquare J A V R S) =
      minorWitnessSquare (reverseLaur J) (reverseLaur A)
        (reverseLaur V) (reverseLaur R) (reverseLaur S) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [leftMinorWitnessSquare, minorWitnessSquare, reverseLaur, opTr]

private theorem reverseLaur_leftMinorWitnessInput (W : Matrix p n (Laur D)) :
    reverseLaur (leftMinorWitnessRows (m := m) (r := r) W) =
      minorWitnessCols (reverseLaur W) := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> simp [leftMinorWitnessRows, minorWitnessCols, reverseLaur, opTr]

private theorem reverseLaur_leftMinorWitnessRead (K : Matrix r q (Laur D)) :
    reverseLaur (leftMinorWitnessRead (m := m) (n := n) K) =
      minorWitnessRead (reverseLaur K) := by
  refine Matrix.ext fun i j => ?_
  rcases j with (j | j) | j <;> simp [leftMinorWitnessRead, minorWitnessRead, reverseLaur, opTr]

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- Opposite transposition of a square carries its inverse to the inverse of the
opposite transposed square. -/
noncomputable def reverseLaurUnit {t : Type*} [Fintype t] [DecidableEq t]
    (J : (Matrix t t (Laur D))ˣ) : (Matrix t t (Laur Dᵐᵒᵖ))ˣ where
  val := reverseLaur J.val
  inv := reverseLaur (J⁻¹).val
  val_inv := by rw [← reverseLaur_mul, J.inv_mul, reverseLaur_one]
  inv_val := by rw [← reverseLaur_mul, J.mul_inv, reverseLaur_one]

/-- The selected left minor makes the two-stage bordered system invertible. -/
theorem isUnit_leftMinorWitnessSquare
    (J : (Matrix m m (Laur D))ˣ) (A : (Matrix n n (Laur D))ˣ)
    (V : Matrix r m (Laur D)) (R : Matrix m r (Laur D)) (S : Matrix n r (Laur D))
    (H : (Matrix r r (Laur D))ˣ) (hH : H.val = V * (J⁻¹).val * R) :
    IsUnit (leftMinorWitnessSquare J.val A.val V R S) := by
  apply (reverseLaur_isUnit _).mp
  rw [reverseLaur_leftMinorWitnessSquare]
  apply isUnit_minorWitnessSquare (reverseLaurUnit J) (reverseLaurUnit A) _ _ _ (reverseLaurUnit H)
  change reverseLaur H.val = reverseLaur R * reverseLaur (J⁻¹).val * reverseLaur V
  rw [hH, reverseLaur_mul, reverseLaur_mul, Matrix.mul_assoc]

/-- The left protocol reads the selected integral coordinates from the bordered solve. -/
theorem leftMinorWitnessSquare_readback
    (J : (Matrix m m (Laur D))ˣ) (A : (Matrix n n (Laur D))ˣ)
    (V : Matrix r m (Laur D)) (R : Matrix m r (Laur D)) (S : Matrix n r (Laur D))
    (H : (Matrix r r (Laur D))ˣ) (hH : H.val = V * (J⁻¹).val * R)
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur D))ˣ)
    (hB : B.val = leftMinorWitnessSquare J.val A.val V R S) (K : Matrix r q (Laur D))
    (W : Matrix p n (Laur D)) :
    leftMinorWitnessRows W * (B⁻¹).val * leftMinorWitnessRead K =
      W * (A⁻¹).val * S * (H⁻¹).val * K := by
  have hH' : (reverseLaurUnit H).val =
      reverseLaur R * ((reverseLaurUnit J)⁻¹).val * reverseLaur V := by
    change reverseLaur H.val = reverseLaur R * reverseLaur (J⁻¹).val * reverseLaur V
    rw [hH, reverseLaur_mul, reverseLaur_mul, Matrix.mul_assoc]
  have hB' : (reverseLaurUnit B).val = minorWitnessSquare
      (reverseLaurUnit J).val (reverseLaurUnit A).val (reverseLaur V) (reverseLaur R)
          (reverseLaur S) := by
    change reverseLaur B.val = _
    rw [hB, reverseLaur_leftMinorWitnessSquare]
    rfl
  have he := minorWitnessSquare_readback (reverseLaurUnit J) (reverseLaurUnit A)
    (reverseLaur V) (reverseLaur R) (reverseLaur S) (reverseLaurUnit H) hH'
    (reverseLaurUnit B) hB' (reverseLaur K) (reverseLaur W)
  apply reverseLaur_injective
  simp only [reverseLaur_mul, reverseLaur_leftMinorWitnessInput, reverseLaur_leftMinorWitnessRead,
    Matrix.mul_assoc]
  change minorWitnessRead (reverseLaur K) * reverseLaur (B⁻¹).val *
      minorWitnessCols (reverseLaur W) =
    reverseLaur K *
        (reverseLaur (H⁻¹).val * (reverseLaur S * (reverseLaur (A⁻¹).val * reverseLaur W))) at he
  simpa only [Matrix.mul_assoc] using he

end Dual

section Affine

variable {E S ι m n r : Type*} [DivisionRing E] [DivisionRing S] [Fintype ι]
  [LinearOrder ι] [WellFoundedLT ι] {h : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- The left witness also has a single affine denominator with two pencils and
the chosen minor's coordinates as its states. -/
noncomputable def leftMinorWitnessCoeffs (J : Option ι → Matrix m m (Laur E))
    (A : Option ι → Matrix n n (Laur E)) (V : Matrix r m (Laur E))
    (R : Matrix m r (Laur E)) (S : Matrix n r (Laur E)) :
    Option ι → Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur E) :=
  borderPencil (fun i => fromBlocks (J i) 0 0 (A i)) (fromRows R (-S)) (fromCols (-V) 0) 0

end Affine

end Counting.FixedJoin
