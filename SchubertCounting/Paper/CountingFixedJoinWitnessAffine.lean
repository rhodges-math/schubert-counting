module

public import SchubertCounting.Paper.CountingJoinMinorWitnessPencil
public import SchubertCounting.Paper.CountingFixedJoinWitnessCompression

/-! # Affine realizations of the selected-minor coordinates -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Readback

variable {D m n r p q : Type*} [DivisionRing D] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- Supply the right-hand side in the target part of the bordered system. -/
def minorWitnessCols (W : Matrix n q D) : Matrix ((m ⊕ n) ⊕ r) q D :=
  fromRows (fromRows 0 W) 0

/-- Read the solution in the selected coordinates, using zero elsewhere. -/
def minorWitnessRead (K : Matrix p r D) : Matrix p ((m ⊕ n) ⊕ r) D :=
  fromCols 0 K

/-- The matrix witness is the output of a single affine inverse with rectangular end maps. -/
theorem minorWitnessSquare_readback (J : (Matrix m m D)ˣ) (A : (Matrix n n D)ˣ)
    (V : Matrix m r D) (R : Matrix r m D) (S : Matrix r n D)
    (H : (Matrix r r D)ˣ) (hH : H.val = R * (J⁻¹).val * V)
    (B : (Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) D)ˣ)
    (hB : B.val = minorWitnessSquare J.val A.val V R S) (K : Matrix p r D) (W : Matrix n q D) :
    minorWitnessRead K * (B⁻¹).val * minorWitnessCols W =
      K * ((H⁻¹).val * (S * ((A⁻¹).val * W))) := by
  let T : Matrix ((m ⊕ n) ⊕ r) q D := (B⁻¹).val * minorWitnessCols W
  have hLower : T.submatrix Sum.inr id = (H⁻¹).val * (S * ((A⁻¹).val * W)) := by
    refine Matrix.ext fun i j => ?_
    have hW : (fun k : (m ⊕ n) ⊕ r => minorWitnessCols W k j) =
        Sum.elim (Sum.elim (0 : m → D) (fun k => W k j)) 0 := by
      funext k
      rcases k with (k | k) | k <;> rfl
    change ((B⁻¹).val *ᵥ (fun k => minorWitnessCols W k j)) (.inr i) =
      ((H⁻¹).val *ᵥ (S *ᵥ ((A⁻¹).val *ᵥ (fun k => W k j)))) i
    rw [hW]
    exact congrFun (minorWitnessSquare_output J A V R S H hH B hB (fun k => W k j)) i
  rw [Matrix.mul_assoc]
  change minorWitnessRead K * T = _
  rw [← hLower]
  refine Matrix.ext fun i j => ?_
  simp [minorWitnessRead, Matrix.mul_apply, Fintype.sum_sum_type]

end Readback

section Affine

variable {E S ι m n r : Type*} [DivisionRing E] [DivisionRing S] [Fintype ι]
  [LinearOrder ι] [WellFoundedLT ι] {h : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- The bordered system for a selected minor has constant selectors and two affine
diagonal blocks. Its state set consists of both pencils and the minor coordinates. -/
noncomputable def minorWitnessCoeffs (J : Option ι → Matrix m m (Laur E))
    (A : Option ι → Matrix n n (Laur E)) (V : Matrix m r (Laur E))
    (R : Matrix r m (Laur E)) (S : Matrix r n (Laur E)) :
    Option ι → Matrix ((m ⊕ n) ⊕ r) ((m ⊕ n) ⊕ r) (Laur E) :=
  borderPencil (fun i => fromBlocks (J i) 0 0 (A i)) (fromRows (-V) 0) (fromCols R (-S)) 0

/-- Grouping the passive copies with each pencil's states retains the three blocks
of the bordered system. -/
def minorWitnessCopies (m n r : Type*) (h : ℕ) :
    (((m × Fin h) ⊕ (n × Fin h)) ⊕ (r × Fin h)) ≃ ((m ⊕ n) ⊕ r) × Fin h :=
  (Equiv.sumCongr (Equiv.sumProdDistrib m n (Fin h)).symm (Equiv.refl _)).trans
    (Equiv.sumProdDistrib (m ⊕ n) r (Fin h)).symm

end Affine

end Counting.FixedJoin
