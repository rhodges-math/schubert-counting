module

public import SchubertCounting.Paper.CountingCoeffPathPointLetterValue

/-!
# Numbered factors for the two path orientations

A column factor multiplies an inverse copy block by an affine coefficient on
the right. A row factor does the multiplication in reverse order.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra FPNormRank SkewFP LeadingCode Matrix

/-- The state count of a factor, in the multiplication order of its code. -/
def coeffPointFactorStates (s d : ℕ) (reverse : Bool) : ℕ :=
  if reverse then 2 * s + (s + s * d) else s * d + (s + 2 * s)

/-- Write a factor in the order of the selected path orientation. -/
def coeffPointFactorCode (F : FieldCode) (z source tuple : List Bool)
    (s g h d index : ℕ) (reverse : Bool) : List Bool :=
  if reverse then
    let k := d * d
    joinCode F z (coeffPointLetterS F z source s g h (index / k))
      (coeffPointInverseBlockS F z source tuple s g h d (index % k / d) (index % k % d))
      g (2 * s) s (s * d) s s
  else coeffPointPathFactorS F z source tuple s g h d index

/-- First inverse copy index stored in a factor. -/
def coeffPointFactorA (d i : ℕ) (hd : 0 < d) : Fin d :=
  ⟨i % (d * d) / d, div_lt_of_lt_mul' (Nat.mod_lt _ (Nat.mul_pos hd hd))⟩

/-- Second inverse copy index stored in a factor. -/
def coeffPointFactorB (d i : ℕ) (hd : 0 < d) : Fin d :=
  ⟨i % (d * d) % d, Nat.mod_lt _ hd⟩

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (Y : Fin h → Matrix (Fin d) (Fin d) (F.K z)) (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w

/-- The matrix represented by a numbered factor. -/
noncomputable def coeffPointFactorValue (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (i : ℕ) (hd : 0 < d) (reverse : Bool) : Matrix (Fin s) (Fin s) E :=
  let C := coeffPointLetterValue S w (i / (d * d))
  let B := copyBlock A (coeffPointFactorA d i hd) (coeffPointFactorB d i hd)
  if reverse then C * B else B * C

/-- Both factor codes are full and their values are the indicated matrix products. -/
theorem coeffPointFactorCode_spec (A : Matrix (Fin s × Fin d) (Fin s × Fin d) E)
    (h₁ : tensMat (coeffPointPencil S w) (optLetter Y) * A = 1)
    (h₂ : A * tensMat (coeffPointPencil S w) (optLetter Y) = 1)
    (i : ℕ) (hd : 0 < d) (reverse : Bool) :
    let m := coeffPointFactorStates s d reverse
    ∃ (T : LinSystem (F.K z) (Fin g) (Fin m) (Fin s) (Fin s))
      (J : Matrix (Fin m) (Fin m) E),
      coeffPointFactorCode F z (sysCode F z S) (subCode F z h d Y) s g h d i reverse =
        sysCode F z T ∧
      T.square w * J = 1 ∧ J * T.square w = 1 ∧
      T.outMat w * J * T.inMat w = coeffPointFactorValue S w A i hd reverse := by
  dsimp only
  let a := coeffPointFactorA d i hd
  let b := coeffPointFactorB d i hd
  let f := i / (d * d)
  let C := coeffPointLetterLin S f
  let Ci := coeffPointLetterInverse S w f
  let B := coeffPointInverseBlockLin S Y a b
  let Bi := A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  obtain ⟨hCL, hCR, hC⟩ := coeffPointLetterLin_value S w f
  obtain ⟨hBL, hBR, hB⟩ := coeffPointInverseBlockLin_value S Y w a b A h₁ h₂
  have hCCode := coeffPointLetterS_eq S f
  have hBCode := coeffPointInverseBlockS_eq S Y a b
  cases reverse
  · refine ⟨joinFin B C, joinFinInv B C w Bi Ci, ?_,
      (joinFinInv_spec B C w hBL hBR hCL hCR).1, (joinFinInv_spec B C w hBL hBR hCL hCR).2, ?_⟩
    · change joinCode F z
        (coeffPointInverseBlockS F z (sysCode F z S) (subCode F z h d Y) s g h d a b)
        (coeffPointLetterS F z (sysCode F z S) s g h f) g (s * d) s (2 * s) s s =
          sysCode F z (joinFin B C)
      rw [hBCode, hCCode, joinCode_eq]
    · exact (joinFin_value B C w Bi Ci).trans (congrArg₂ (· * ·) hB hC)
  · refine ⟨joinFin C B, joinFinInv C B w Ci Bi, ?_,
      (joinFinInv_spec C B w hCL hCR hBL hBR).1, (joinFinInv_spec C B w hCL hCR hBL hBR).2, ?_⟩
    · change joinCode F z
        (coeffPointLetterS F z (sysCode F z S) s g h f)
        (coeffPointInverseBlockS F z (sysCode F z S) (subCode F z h d Y) s g h d a b)
        g (2 * s) s (s * d) s s = sysCode F z (joinFin C B)
      rw [hCCode, hBCode, joinCode_eq]
    · exact (joinFin_value C B w Ci Bi).trans (congrArg₂ (· * ·) hC hB)

end Counting
