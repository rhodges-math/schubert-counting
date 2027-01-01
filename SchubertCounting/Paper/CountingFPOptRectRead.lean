module

public import SchubertCounting.Paper.CountingFPCanonMatrix
public import SchubertCounting.Paper.CountingFPNormRankBord

/-!
# Reading bordered entries of a rectangular linear system

The coefficient block followed by the row and column indices determines an entry of
the system code. Matrix assembly uses this reader without changing the constituent codes.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields SkewFP FPNormRank FPLinearAlgebra Complexity LinearProgramming

variable (F : FieldCode)

/-- Read one bordered coefficient of a general rectangular system. -/
def rectBorderRead (z σ : List Bool) (m p q l i j : ℕ) : List Bool :=
  blockOf (F.w z) σ (l * ((m + p) * (m + q)) + (i * (m + q) + j))

variable {F}

/-- Reading the bordered coefficient gives the exact field code of the indicated entry. -/
theorem rectBorderRead_eq {z : List Bool} {g m p q : ℕ}
    (S : LinSystem (F.K z) (Fin g) (Fin m) (Fin q) (Fin p))
    {l i j : ℕ} (hl : l < 2 * g + 1) (hi : i < m + p) (hj : j < m + q) :
    rectBorderRead F z (sysCode F z S) m p q l i j =
      F.enc z (bordL S l (finSumFinEquiv.symm ⟨i, hi⟩) (finSumFinEquiv.symm ⟨j, hj⟩)) := by
  rw [rectBorderRead, blockOf_sysCode S hl (mk_lt_mul hi hj), (FieldCode.div_mod_pos hj).1,
    (FieldCode.div_mod_pos hj).2, bordAt_eq_bordL, dite_eq_left ⟨hi, hj⟩]

/-- Reading one bordered entry of a rectangular system is polynomial-time. -/
theorem rectBorderRead_FP {Z X : List Bool → List Bool} {M P Q L I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hL : UnaryFn L) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun w => rectBorderRead F (Z w) (X w) (M w) (P w) (Q w) (L w) (I w) (J w)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) hX
    ((hL.mul ((hM.add hP).mul (hM.add hQ))).add ((hI.mul (hM.add hQ)).add hJ))

end Counting.OptFP

