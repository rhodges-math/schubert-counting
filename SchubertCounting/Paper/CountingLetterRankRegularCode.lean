module

public import SchubertCounting.Paper.CountingLetterRankTabField
public import SchubertCounting.Paper.CountingLetterRankFullBase
public import SchubertCounting.FPFields.TowerCoordinateBlocks

/-! # Executable descent of a working-field substitution to the base field

An entry of the descended tuple is one relative coordinate of an original
entry times a basis vector. Multiplication is the coded working-field
operation and the relative coordinate is a block of its output.
-/

@[expose] public section

namespace Counting.FPNormRank.TabRankShape

open Complexity FPFields FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

noncomputable section

variable (Q : TabRankShape)

/-- The basis size of the working extension over the original field. -/
abbrev relativeDegree (z : List Bool) : ℕ := max 1 (Q.workDegree z)

/-- The relative degree is polynomial-time in unary. -/
theorem relativeDegree_unary : UnaryFn Q.relativeDegree :=
  (UnaryFn.const 1).max Q.workDegree_unary

/-- A single entry of the regular-matrix expansion of a tuple over the working field. -/
def regularSubstitutionEntryS (z ys : List Bool) (h f i j : ℕ) : List Bool :=
  let d := Q.relativeDegree z
  towerCoeffS (rankPrime z) (Q.baseDim z) (i % d) <|
    Q.working.mul z (ryS Q.working z ys h f (i / d) (j / d))
      (towerBasisS rankPrime Q.baseDim Q.workDegree z (j % d))

/-- The expanded tuple of matrices over the original field, in row-major order. -/
def regularSubstitutionS (z ys : List Bool) (e h : ℕ) : List Bool :=
  let s := h * Q.relativeDegree z
  (List.range (e * (s * s))).flatMap fun v =>
    Q.regularSubstitutionEntryS z ys h (v / (s * s)) (v % (s * s) / s) (v % (s * s) % s)

/-- A single regular-matrix entry of a substitution is computable in polynomial time. -/
theorem regularSubstitutionEntryS_FP {Z Ys : List Bool → List Bool}
    {H Fi I J : List Bool → ℕ} (hZ : Z ∈ FP) (hY : Ys ∈ FP)
    (hH : UnaryFn H) (hF : UnaryFn Fi) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun q => Q.regularSubstitutionEntryS (Z q) (Ys q) (H q) (Fi q) (I q) (J q)) ∈ FP := by
  have hRel := Q.relativeDegree_unary.comp hZ
  exact towerCoeffS_FP (UnaryFn.const 2) (Q.baseDim_unary.comp hZ) (hI.mod hRel)
    (Q.working.mul_FP hZ (ryS_FP (F := Q.working) hZ hY hH hF (hI.div hRel) (hJ.div hRel))
      (towerBasisS_FP rankPrime Q.baseDim Q.workDegree (UnaryFn.const 2)
        Q.baseDim_unary Q.workDegree_unary hZ (hJ.mod hRel)))

section Semantics

variable (z : List Bool) [Algebra (Q.base.K z) (Q.working.K z)]

local notation "S" => Q.relativeDegree z

/-- The code operation expands every entry in the multiplication matrix of the relative basis. -/
theorem regularSubstitutionS_code (b : Module.Basis (Fin S) (Q.base.K z) (Q.working.K z))
    (hBasis : ∀ j, towerBasisS rankPrime Q.baseDim Q.workDegree z j.val = Q.working.enc z (b j))
    (hCoeff : ∀ a j, towerCoeffS (rankPrime z) (Q.baseDim z) j.val (Q.working.enc z a) =
      Q.base.enc z (b.repr a j)) {e h : ℕ}
    (Y : Fin e → Matrix (Fin h) (Fin h) (Q.working.K z)) :
    Q.regularSubstitutionS z (subCode Q.working z e h Y) e h =
      subCode Q.base z e (h * S) (fun f => regularSubMatrix b (Y f)) := by
  unfold regularSubstitutionS subCode
  refine List.flatMap_congr fun v hv => ?_
  let H := h * S
  let f := v / (H * H)
  let i := v % (H * H) / H
  let j := v % (H * H) % H
  have hv' := List.mem_range.mp hv
  have hf : f < e := div_lt_of_lt_mul' hv'
  have hi : i < H := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')
  have hj : j < H := mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv')
  have hi₁ : i / S < h := div_lt_of_lt_mul' hi
  have hj₁ : j / S < h := div_lt_of_lt_mul' hj
  have hi₂ : i % S < S := mod_lt_of_lt_mul' hi
  have hj₂ : j % S < S := mod_lt_of_lt_mul' hj
  change Q.regularSubstitutionEntryS z (subCode Q.working z e h Y) h f i j =
    Q.base.enc z (yAt (fun l => regularSubMatrix b (Y l)) f i j)
  rw [regularSubstitutionEntryS]
  dsimp only
  rw [ryS_subCode Y hf hi₁ hj₁]
  rw [yAt, dite_eq_left ⟨hf, hi₁, hj₁⟩, hBasis ⟨j % S, hj₂⟩,
    Q.working.mul_enc, hCoeff _ ⟨i % S, hi₂⟩,
    yAt, dite_eq_left ⟨hf, hi, hj⟩]
  rfl

end Semantics

end

end Counting.FPNormRank.TabRankShape
