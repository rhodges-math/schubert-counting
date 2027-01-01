module

public import SchubertCounting.FPLinearAlgebra.ExtCodeEnc

/-!
# Inverses on codes of the finite fields `𝔽_p[X]/(q)`

For `q = X^e + c_{e-1} X^(e-1) + ⋯ + c_0` irreducible over `𝔽_p`, with `p`, `e` and the
coefficients read from the input `z`, the elements of `AdjoinRoot q` are written by their
coordinates in `1, θ, …, θ^(e-1)`, each a unary code of width `p`. The inverse of `a ≠ 0` is
computed by solving the linear system of multiplication by `a` over `𝔽_p` with the elimination of
`FPLinearAlgebra.FieldCode.solveS` for `FPLinearAlgebra.zmodCode`
(`FPLinearAlgebra.invS_extEnc`).
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

variable (P Ee : List Bool → ℕ) (c : List Bool → ℕ → ℕ) (hP : UnaryFn P)
  (hprime : ∀ z, (P z).Prime)

/-- **The inverse on codes**: `0` on the code of `0`, otherwise the solution of the system of
multiplication by the element with right side the code of `1`. -/
def invS (z x : List Bool) : List Bool :=
  if isZeroS (P z) (Ee z) x then zeroVecS (P z) (Ee z) else
    ((zmodCode P hP hprime).solveS z (Ee z) (Ee z) (maS (P z) (Ee z) (c z) x)
      (oneVecS (P z) (Ee z))).drop 1

/-- **The inverse on codes computes the inverse.** -/
theorem invS_extEnc (z : List Bool) (he : 0 < Ee z) [Fact (P z).Prime] [NeZero (P z)]
    [Fact (Irreducible (extPoly (P z) (Ee z) (c z)))]
    (a : AdjoinRoot (extPoly (P z) (Ee z) (c z))) :
    invS P Ee c hP hprime z (extEnc (P z) (Ee z) (c z) a) = extEnc (P z) (Ee z) (c z) a⁻¹ := by
  set F := zmodCode P hP hprime
  by_cases ha : a = 0
  · subst ha
    simp only [invS, isZeroS_extEnc, decide_true, ↓reduceIte, inv_zero, zeroVecS_eq (c := c z)]
  set B := extBasis (P z) (Ee z) (c z)
  set θ := AdjoinRoot.root (extPoly (P z) (Ee z) (c z))
  let A : ℕ → ℕ → ZMod (P z) := fun l j => crd B (a * θ ^ j) l
  let y : ℕ → ZMod (P z) := fun l => if l = 0 then 1 else 0
  have hA : maS (P z) (Ee z) (c z) (extEnc (P z) (Ee z) (c z) a) = F.matEnc z A (Ee z) (Ee z) := by
    rw [maS_extEnc he]; rfl
  have hy : oneVecS (P z) (Ee z) = F.vecEnc z y (Ee z) := by
    refine List.flatMap_congr fun l _ => ?_
    show _ = ucode (P z) (y l).val
    simp only [y]
    split_ifs
    · rw [ZMod.val_one_eq_one_mod]
    · rw [ZMod.val_zero]
  have hsol : Solves (K := ZMod (P z)) A (Ee z) (Ee z) (fun j => crd B a⁻¹ j) y :=
    fun l hl => solves_of_mul_eq_one extBasis_pow he (mul_inv_cancel₀ ha) l hl
  have hfree : pivAt (gjRun (Ee z) (Ee z + 1) (augMat (K := ZMod (P z)) A y (Ee z))) (Ee z + 1)
      (rowStart (gjRun (Ee z) (Ee z + 1) (augMat (K := ZMod (P z)) A y (Ee z))) (Ee z) (Ee z + 1))
      (Ee z) = rowStart (gjRun (Ee z) (Ee z + 1) (augMat (K := ZMod (P z)) A y (Ee z))) (Ee z)
        (Ee z + 1) := by
    by_contra hne
    exact not_solves_of_piv _ _ _ _ hne _ hsol
  have hx := solves_of_free _ _ _ _ hfree
  set x := solveVec (gjRun (Ee z) (Ee z + 1) (augMat (K := ZMod (P z)) A y (Ee z))) (Ee z)
    (rowStart (gjRun (Ee z) (Ee z + 1) (augMat (K := ZMod (P z)) A y (Ee z))) (Ee z) (Ee z + 1))
  have hinv : combo θ (Ee z) x = a⁻¹ :=
    eq_inv_of_mul_eq_one_right (mul_combo_of_solves extBasis_pow he a fun l hl => hx l hl)
  simp only [invS, isZeroS_extEnc, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
  rw [hA, hy, F.solveS_enc A y, List.singleton_append, List.drop_succ_cons, List.drop_zero]
  refine List.flatMap_congr fun l hl => ?_
  rw [← hinv, crd_combo extBasis_pow x (List.mem_range.mp hl)]
  rfl

variable (hE : UnaryFn Ee) (hc : UnaryFn fun y => c (pairFst y) (pairSnd y).length)
  (hpos : ∀ z, 0 < Ee z) (hirr : ∀ z, Irreducible (extPoly (P z) (Ee z) (c z)))

end FPLinearAlgebra
