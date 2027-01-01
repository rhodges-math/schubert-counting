module

public import SchubertCounting.Paper.CountingPrimeGenEval
public import SchubertCounting.Paper.CountingLatticeLeading

/-!
# Matrices of computations

Products of matrices of computations (`Counting.exprMul`, `Counting.exprMulVec`) evaluate to the
products of the values, in any ring (`Counting.eval_exprMul`). The
matrices `A_f`, `E_0` and `Σ` of data `A_f = π^{b_f} B_f((π^{a_i} U_i)_i)` over `𝕜` are matrices
of computations
(`Counting.rawExpr`, `Counting.obsExpr`, `Counting.sigmaExpr`), with values the matrices
themselves in `𝔻((π))` and `π^{b_f} B_f((π^{a_i} X_i)_i)`, … at the generic matrices.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

section Mul

variable {K : Type*} [Field K] {ι : Type*} {R : Type*} [Ring R] (c : K →+* R) (X : ι → R)

/-- The product of two matrices of computations. -/
noncomputable def exprMul {l m n : Type*} [Fintype m] (A : Matrix l m (RatExpr K ι))
    (B : Matrix m n (RatExpr K ι)) : Matrix l n (RatExpr K ι) := fun i j =>
  exprSum ((Finset.univ : Finset m).toList.map fun t => .mul (A i t) (B t j))

/-- A matrix of computations times a vector of computations. -/
noncomputable def exprMulVec {m n : Type*} [Fintype n] (A : Matrix m n (RatExpr K ι))
    (v : n → RatExpr K ι) : m → RatExpr K ι := fun i =>
  exprSum ((Finset.univ : Finset n).toList.map fun t => .mul (A i t) (v t))

/-- **Values of a product of matrices of computations.** -/
theorem eval_exprMul {l m n : Type*} [Fintype m] {A : Matrix l m (RatExpr K ι)}
    {B : Matrix m n (RatExpr K ι)} {MA : Matrix l m R} {MB : Matrix m n R}
    (hA : ∀ i j, (A i j).Eval c X (MA i j)) (hB : ∀ i j, (B i j).Eval c X (MB i j)) (i : l)
    (j : n) : (exprMul A B i j).Eval c X ((MA * MB) i j) := by
  have := eval_exprSum c X (fun t => .mul (A i t) (B t j)) (fun t => MA i t * MB t j)
    (Finset.univ : Finset m).toList fun t _ => .mul (hA i t) (hB t j)
  rwa [Finset.sum_map_toList] at this

end Mul

section Data

variable {k : Type} [Field k] {r s : ℕ} {F : Type} (P : OptData k r s F)

/-- The entries of `A_f = π^{b_f} B_f(π^{a_i} U_i)` as computations. -/
noncomputable def rawExpr (f : F) : Matrix (Fin s) (Fin s) (RatExpr k (Option (Fin r))) :=
  fun i j => .mul (piExpr (P.b f)) (ncExpr (K := k) (P.B f i j))

/-- The rows of `E_0` as computations. -/
noncomputable def obsExpr {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ) :
    Matrix (Fin t) (Fin s) (RatExpr k (Option (Fin r))) :=
  fun i j => .mul (piExpr (e0 i)) (ncExpr (K := k) (E0 i j))

/-- `Σ = diag(π^{g_j})` as computations. -/
noncomputable def sigmaExpr : Matrix (Fin s) (Fin s) (RatExpr k (Option (Fin r))) :=
  fun i j => if i = j then piExpr (P.g i) else .const 0

/-- `π · π⁻¹ = 1` at the letters of `𝔻((π))`. -/
theorem compLetter_none_inv (a : Fin r → ℤ) :
    compLetter (k := k) (r := r) a none * piPow (-1) = 1 ∧
      piPow (-1) * compLetter (k := k) (r := r) a none = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [show compLetter (k := k) (r := r) a none = piPow 1 from rfl, piPow_mul]; rfl

/-- The constants of `𝕜` through `𝕜 → 𝕜`. -/
theorem constL_comp_id : (constL k r).comp (algebraMap k k) = constL k r := by
  rw [Algebra.algebraMap_self, RingHom.comp_id]

/-- `A_f` is the value of its computations. -/
theorem eval_rawExpr_L (f : F) (i j : Fin s) :
    (rawExpr P f i j).Eval (constL k r) (compLetter P.a) (P.rawMat k f i j) := by
  have h := RatExpr.Eval.mul (eval_piExpr (constL k r) (compLetter_none_inv P.a).1
    (compLetter_none_inv P.a).2 (P.b f)) (eval_ncExpr (constL k r) (compLetter P.a) (P.B f i j))
  rw [piVal_compLetter, constL_comp_id] at h
  exact h

/-- `E_0` is the value of its computations. -/
theorem eval_obsExpr_L {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (i : Fin t) (j : Fin s) :
    (obsExpr E0 e0 i j).Eval (constL k r) (compLetter P.a) (P.obsMat E0 e0 i j) := by
  have h := RatExpr.Eval.mul (eval_piExpr (constL k r) (compLetter_none_inv P.a).1
    (compLetter_none_inv P.a).2 (e0 i)) (eval_ncExpr (constL k r) (compLetter P.a) (E0 i j))
  rw [piVal_compLetter, constL_comp_id] at h
  exact h

/-- `Σ` is the value of its computations. -/
theorem eval_sigmaExpr_L (i j : Fin s) :
    (sigmaExpr P i j).Eval (constL k r) (compLetter P.a) (P.sigmaMat i j) := by
  unfold sigmaExpr OptData.sigmaMat
  rw [diagonal_apply]
  split_ifs with h
  · subst h
    have := eval_piExpr (constL k r) (compLetter_none_inv P.a).1 (compLetter_none_inv P.a).2
      (P.g i)
    rwa [piVal_compLetter] at this
  · have := RatExpr.Eval.const (c := ⇑(constL k r)) (X := compLetter P.a) (0 : k)
    rwa [map_zero] at this

variable {ℓ : ℕ}

/-- The constants of `Mat_ℓ(F_ℓ((π)))` over `𝕜`. -/
noncomputable abbrev genC : k →+* Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField k r ℓ)) :=
  algebraMap k _

/-- The generic value of `A_f`. -/
theorem eval_rawExpr_gen (f : F) (i j : Fin s) :
    (rawExpr P f i j).Eval (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a)
      ((diagonal fun _ => HahnSeries.single (P.b f) 1) *
        ncEval (genC (ℓ := ℓ)) (fun i => genLetter (k := k) ℓ P.a (some i)) (P.B f i j)) := by
  have h := RatExpr.Eval.mul (eval_piExpr (genC (ℓ := ℓ)) (genLetter_none_genPiInv P.a).1
    (genLetter_none_genPiInv P.a).2 (P.b f))
    (eval_ncExpr (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a) (P.B f i j))
  rw [piVal_genLetterK, Algebra.algebraMap_self, RingHom.comp_id] at h
  exact h

/-- The generic value of `E_0`. -/
theorem eval_obsExpr_gen {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r)) (e0 : Fin t → ℤ)
    (i : Fin t) (j : Fin s) :
    (obsExpr E0 e0 i j).Eval (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a)
      ((diagonal fun _ => HahnSeries.single (e0 i) 1) *
        ncEval (genC (ℓ := ℓ)) (fun i => genLetter (k := k) ℓ P.a (some i)) (E0 i j)) := by
  have h := RatExpr.Eval.mul (eval_piExpr (genC (ℓ := ℓ)) (genLetter_none_genPiInv P.a).1
    (genLetter_none_genPiInv P.a).2 (e0 i))
    (eval_ncExpr (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a) (E0 i j))
  rw [piVal_genLetterK, Algebra.algebraMap_self, RingHom.comp_id] at h
  exact h

/-- The generic value of `Σ`. -/
theorem eval_sigmaExpr_gen (i j : Fin s) :
    (sigmaExpr P i j).Eval (genC (ℓ := ℓ)) (genLetter (k := k) ℓ P.a)
      (if i = j then diagonal fun _ => HahnSeries.single (P.g i) 1 else 0) := by
  unfold sigmaExpr
  split_ifs with h
  · have := eval_piExpr (genC (ℓ := ℓ)) (genLetter_none_genPiInv (K := k) P.a).1
      (genLetter_none_genPiInv P.a).2 (P.g i)
    rwa [piVal_genLetterK] at this
  · have := RatExpr.Eval.const (c := ⇑(genC (k := k) (r := r) (ℓ := ℓ)))
      (X := genLetter (k := k) ℓ P.a) (0 : k)
    rwa [map_zero] at this

end Data

end Counting
