module

public import SchubertCounting.Paper.CountingPrimeGenEval
public import SchubertCounting.Paper.CountingRankFiniteMain
public import SchubertCounting.Paper.CountingRankOptFormula

/-!
# Evaluation at generic matrices for the second pencil

For each fixed second substitution, evaluation at generic first matrices of some common size `ℓ`
realizes its rank and, in the full case, multiplies its determinant order by `ℓ`. For data
`A_f = π^{b_f} B_f((π^{a_i} U_i)_i)` over `𝕜`, a finite field `K ⊇ 𝕜` and `Y_f ∈ Mat_h(K)`, there is
`ℓ ≥ 1` such that (`Counting.exists_fv_second`): if the determinant of the generic value of `H(Y)`
is nonzero, `H(Y)` is invertible over `𝔻_K((π))`; and if `orddet H(Y) = d`, the determinant of the
generic value is nonzero of order `ℓ d`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Finite K] {r s : ℕ} {F : Type}
  [Fintype F]

/-- **Evaluation at generic matrices for `H(Y)`**: a generic size `ℓ` at which a nonzero determinant
forces invertibility and determinant orders are multiplied by `ℓ`. -/
theorem exists_fv_second (P : OptData k r s F) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) :
    ∃ ℓ, 0 < ℓ ∧ ((flatMat (primeGenVal P Y ℓ)).det ≠ 0 → IsUnit (P.secondPencil K Y)) ∧
      ∀ d, IsOrdDet (P.secondPencil K Y) d → (flatMat (primeGenVal P Y ℓ)).det ≠ 0 ∧
        (flatMat (primeGenVal P Y ℓ)).det.order = ℓ * d := by
  let e : Fin (s * h) ≃ Fin s × Fin h := finProdFinEquiv.symm
  let E : Unit → Matrix (Fin (s * h)) (Fin (s * h)) (RatExpr K (Option (Fin r))) :=
    fun _ => (secondExpr P Y).submatrix e e
  obtain ⟨ℓ, hℓ, hfv⟩ := finiteValues_holds K (Or.inl inferInstance) r {P.a} Unit Unit
    (fun _ => s * h) (fun _ => s * h) (fun _ => s * h) E E fun a ha => by
      rw [Finset.mem_singleton] at ha
      subst ha
      exact ⟨fun _ i j => ⟨_, eval_secondExpr_L P Y (e i) (e j)⟩,
        fun _ i j => ⟨_, eval_secondExpr_L P Y (e i) (e j)⟩⟩
  obtain ⟨-, -, h3, h4⟩ := hfv P.a (Finset.mem_singleton_self _)
  let Mℓ : Matrix (Fin (s * h)) (Fin (s * h)) (Matrix (Fin ℓ) (Fin ℓ) _) :=
    fun i j => primeGenVal P Y ℓ (e i) (e j)
  have hgen : ∀ i j, (E () i j).Eval (algebraMap K _) (genLetter ℓ P.a) (Mℓ i j) :=
    fun i j => eval_secondExpr_genK P Y (e i) (e j)
  have hlow : ∀ i j, (E () i j).Eval (constL K r) (compLetter P.a)
      ((P.secondPencil K Y).submatrix e e i j) :=
    fun i j => eval_secondExpr_L P Y (e i) (e j)
  have hdet : (flatMat Mℓ).det = (flatMat (primeGenVal P Y ℓ)).det := by
    have : flatMat Mℓ = (flatMat (primeGenVal P Y ℓ)).submatrix (e.prodCongr (Equiv.refl _))
        (e.prodCongr (Equiv.refl _)) := rfl
    rw [this, det_submatrix_equiv_self]
  refine ⟨ℓ, hℓ, fun hne => ?_, fun d hd => ?_⟩
  · have hr := h3 () _ Mℓ hlow hgen
    have hu : IsUnit (flatMat Mℓ) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]
      exact isUnit_iff_ne_zero.mpr hne
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hr
    have hr' : rightRank ((P.secondPencil K Y).submatrix e e) = Fintype.card (Fin (s * h)) := by
      rw [Fintype.card_fin]
      exact Nat.eq_of_mul_eq_mul_right hℓ hr
    have := isUnit_submatrix (isUnit_of_rightRank_eq hr') e.symm
    simpa [Matrix.submatrix_submatrix] using this
  · rw [← hdet]
    exact h4 () _ Mℓ d hlow hgen (hd.submatrix e)

end Counting
