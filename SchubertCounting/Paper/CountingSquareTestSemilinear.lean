module

public import SchubertCounting.Paper.CountingFoldedKernel

/-! # The semilinear map on the kernel of a Frobenius-covariant matrix

Let `R` be a division ring with a ring endomorphism `ψ` satisfying `ψ^h = id`, let `z ∈ R` be
central, and let `J` be a square matrix fixed by `ψ` with `J^h = z Id`. If `ψ(B) = J⁻¹ B J`, i.e.
`B J = J ψ(B)`, then `φ(v) = J ψ(v)` maps the right kernel `V` of `B` into itself, is
`ψ`-semilinear, and satisfies `φ^h = z id_V` (`sqPhi_iterate`). In the coordinates of a right basis
of `V`, `φ` is `x ↦ C ψ(x)` and (7.34) `C ψ(C) ⋯ ψ^{h-1}(C) = z Id_r` (`sqKernel_coordinates`).
These are the two claims of the divisibility step in the proof of Lemma 7.27.
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {R : Type*} [DivisionRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The `ψ`-semilinear map `φ(v) = J ψ(v)` of the divisibility step in the proof of Lemma 7.27. -/
def sqPhi (ψ : R →+* R) (J : Matrix n n R) (v : n → R) : n → R := J *ᵥ (ψ ∘ v)

private theorem sqPow_map (ψ : R →+* R) (J : Matrix n n R) (hJ : J.map ψ = J) (i : ℕ) :
    (J ^ i).map ψ = J ^ i := by
  induction i with
  | zero => rw [pow_zero, Matrix.map_one _ (map_zero _) (map_one _)]
  | succ i ih => rw [pow_succ, Matrix.map_mul, ih, hJ]

/-- The iterates of `φ`: `φ^j(v) = J^j ψ^j(v)`. -/
theorem sqPhi_iterate_apply (ψ : R →+* R) (J : Matrix n n R) (hJ : J.map ψ = J) (j : ℕ)
    (v : n → R) : (sqPhi ψ J)^[j] v = J ^ j *ᵥ ((ψ^[j]) ∘ v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, sqPhi]
    have hm : ψ ∘ (J ^ j *ᵥ ((ψ^[j]) ∘ v)) = (J ^ j).map ψ *ᵥ ((ψ^[j + 1]) ∘ v) := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul,
        Function.iterate_succ_apply', Matrix.map_apply]
    rw [hm, sqPow_map ψ J hJ, Matrix.mulVec_mulVec, ← pow_succ']

/-- `φ^h = z id`, since `J^h = z Id` and `ψ^h = id`. -/
theorem sqPhi_iterate (ψ : R →+* R) (J : Matrix n n R) (h : ℕ) (z : R) (hψ : (ψ^[h]) = id)
    (hJ : J.map ψ = J) (hJh : J ^ h = diagonal fun _ => z) (v : n → R) :
    (sqPhi ψ J)^[h] v = fun p => z * v p := by
  rw [sqPhi_iterate_apply ψ J hJ, hJh, hψ]
  funext p
  simp [Matrix.mulVec_diagonal]

omit [DecidableEq n] in
private theorem sqBasisRange (K : Submodule Rᵐᵒᵖ (n → R)) :
    ∃ X : Matrix n (Fin (finrank Rᵐᵒᵖ K)) R,
      Function.Injective (mulVecRight X) ∧ LinearMap.range (mulVecRight X) = K := by
  let b := Module.finBasis Rᵐᵒᵖ K
  let r := finrank Rᵐᵒᵖ K
  let e : (Fin r → R) ≃ₗ[Rᵐᵒᵖ] K :=
    (LinearEquiv.piCongrRight fun _ => opEquivSelf (E := R)).trans b.equivFun.symm
  let F := K.subtype.comp e.toLinearMap
  let X := linMat F
  have hX (v : Fin r → R) : mulVecRight X v = (e v : n → R) := linMat_mulVec F v
  refine ⟨X, ?_, ?_⟩
  · intro v w h
    rw [hX, hX] at h
    exact e.injective (Subtype.ext h)
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      rw [hX]
      exact (e v).2
    · intro hw
      exact ⟨e.symm ⟨w, hw⟩, by rw [hX, e.apply_symm_apply]⟩

/-- The product `C ψ(C) ⋯ ψ^{j-1}(C)` of (7.34). -/
noncomputable def sqSemilinearProduct {r : Type*} [Fintype r] [DecidableEq r] (ψ : R →+* R)
    (C : Matrix r r R) : ℕ → Matrix r r R
  | 0 => 1
  | j + 1 => C * (sqSemilinearProduct ψ C j).map ψ

/-- A right basis `X` of the kernel of a covariant matrix and the coordinate matrix `C` of `φ`:
`J ψ(X) = X C`, and (7.34) `C ψ(C) ⋯ ψ^{h-1}(C) = z Id_r` with `r = dim ker B`. -/
theorem sqKernel_coordinates (ψ : R →+* R) (B J : Matrix n n R) (h : ℕ) (z : R)
    (hz : ∀ x, Commute z x) (hψ : (ψ^[h]) = id) (hJ : J.map ψ = J)
    (hJh : J ^ h = diagonal fun _ => z) (hB : B * J = J * B.map ψ) :
    ∃ (X : Matrix n (Fin (rightNullity B)) R)
      (C : Matrix (Fin (rightNullity B)) (Fin (rightNullity B)) R),
      Function.Injective (mulVecRight X) ∧ LinearMap.range (mulVecRight X) = rightKer B ∧
      J * X.map ψ = X * C ∧ sqSemilinearProduct ψ C h = diagonal fun _ => z := by
  obtain ⟨X, hInj, hRange⟩ : ∃ X : Matrix n (Fin (rightNullity B)) R,
      Function.Injective (mulVecRight X) ∧ LinearMap.range (mulVecRight X) = rightKer B :=
    sqBasisRange (rightKer B)
  have hBX : B * X = 0 := by
    refine matrix_eq_of_mulVec fun v => ?_
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    have hv := LinearMap.mem_range_self (mulVecRight X) v
    rw [hRange] at hv
    exact mem_rightKer.mp hv
  let Y := J * X.map ψ
  have hBY : B * Y = 0 := by
    change B * (J * X.map ψ) = 0
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.map_mul, hBX,
      Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
  have hY (j : Fin (rightNullity B)) : ∃ v, mulVecRight X v = Y.col j := by
    apply LinearMap.mem_range.mp
    rw [hRange, mem_rightKer, ← Matrix.col_mul_eq_mulVec_col, hBY]
    rfl
  let C := Matrix.of fun i j => (Classical.choose (hY j)) i
  have hXC : J * X.map ψ = X * C := by
    change Y = X * C
    refine Matrix.ext fun i j => ?_
    exact (congrFun (Classical.choose_spec (hY j)) i).symm
  refine ⟨X, C, hInj, hRange, hXC, ?_⟩
  have hP := sqPow_map ψ J hJ
  have hIter (j : ℕ) : J ^ j * X.map (ψ^[j]) = X * sqSemilinearProduct ψ C j := by
    induction j with
    | zero =>
      rw [pow_zero, Matrix.one_mul, sqSemilinearProduct, Matrix.mul_one]
      rfl
    | succ j ih =>
      calc
        _ = J * (J ^ j * X.map (ψ^[j])).map ψ := by
          rw [Matrix.map_mul, hP, Matrix.map_map, ← Function.iterate_succ', pow_succ',
            Matrix.mul_assoc]
        _ = X * sqSemilinearProduct ψ C (j + 1) := by
          rw [ih, Matrix.map_mul, ← Matrix.mul_assoc, hXC, Matrix.mul_assoc,
            sqSemilinearProduct]
  have hp := hIter h
  rw [hJh, hψ, Matrix.map_id] at hp
  have hComm : (diagonal fun _ => z : Matrix n n R) * X =
      X * (diagonal fun _ => z : Matrix (Fin (rightNullity B)) (Fin (rightNullity B)) R) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact hz _
  rw [hComm] at hp
  apply matrix_eq_of_mulVec
  intro v
  apply hInj
  simp only [mulVecRight_apply, Matrix.mulVec_mulVec, ← hp]

end Counting
