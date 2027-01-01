module

public import SchubertCounting.Paper.CountingTensorExpressionDomain

/-! # Rational identities at two-group tensor substitutions

A vanished scalar output has a bordered square of rank at most the order of its
defining square. The tensor rank bound and the Schur complement preserve this
identity at every tensor point where the original inverses exist.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

private theorem sysMatR_map_alg {k R S ι : Type*} [Field k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] [Fintype ι] [DecidableEq ι] (φ : R →ₐ[k] S)
    (X : ι → R) (e : RatExpr k ι) :
    (sysMatR X e).map φ = sysMatR (φ ∘ X) e := by
  refine Matrix.ext fun p q => ?_
  simp only [sysMatR, evalPencilR, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul,
    AlgHom.commutes, Function.comp_apply]

private theorem evalR_output_zero_of_rank {K W k ι : Type} [Field K] [Field k] [Algebra k K]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    {X : ι → Matrix W W K} {e : RatExpr k ι} {y : Matrix W W K}
    (he : e.Eval (algebraMap k _) X y)
    (hRank : (flatMat (sysMatR X (.inv e))).rank ≤ Fintype.card W * Fintype.card e.Idx) :
    y = 0 := by
  let f := Fintype.equivFin W
  let φ := Matrix.reindexAlgEquiv k K f
  have he' := he.map φ.toRingHom
  have hcomp : (φ.toRingHom ∘ (algebraMap k _)) =
      algebraMap k (Matrix (Fin (Fintype.card W)) (Fin (Fintype.card W)) K) :=
    funext fun c => φ.commutes c
  rw [hcomp] at he'
  change e.Eval (algebraMap k _) (φ.toAlgHom ∘ X) (φ y) at he'
  have hm := sysMatR_map_alg φ.toAlgHom X (.inv e)
  have hr :
      (flatMat (sysMatR (φ.toAlgHom ∘ X) (.inv e))).rank ≤ Fintype.card W * Fintype.card e.Idx := by
    let p := (Equiv.refl (RatExpr.Idx (.inv e))).prodCongr f
    have hP : flatMat (sysMatR (φ.toAlgHom ∘ X) (.inv e)) =
        reindex p p (flatMat (sysMatR X (.inv e))) := by
      rw [← hm]
      exact Matrix.ext fun _ _ => rfl
    rwa [hP, Matrix.rank_reindex]
  have hz := output_eq_zero_of_rank_le (evalR_realizesR kerCrit_matrix he') hr
  exact φ.injective (hz.trans φ.map_zero.symm)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g r a b : ℕ}

/-- Equal division-ring expressions agree at every common ordinary tensor evaluation. -/
theorem twoGroup_rational_identity {e f : RatExpr k (Fin g ⊕ Fin r)}
    {x : TwoGroupField k (Fin g) (Fin r)}
    (he : e.Eval TwoGroupField.const TwoGroupField.letter x)
    (hf : f.Eval TwoGroupField.const TwoGroupField.letter x)
    (X : Fin g → Matrix (Fin a) (Fin a) K) (Y : Fin r → Matrix (Fin b) (Fin b) K)
    {u v : Matrix (Fin b × Fin a) (Fin b × Fin a) K}
    (he' : e.Eval (algebraMap k _) (tensorLetters X Y) u)
    (hf' : f.Eval (algebraMap k _) (tensorLetters X Y) v) : u = v := by
  let D := TwoGroupField k (Fin g) (Fin r)
  let _ : Algebra k D := TwoGroupField.algebra
  let d : RatExpr k (Fin g ⊕ Fin r) := .add e (.mul (.const (-1)) f)
  have hzero : d.Eval (algebraMap k D) TwoGroupField.letter 0 := by
    simpa only [map_neg, map_one, neg_one_mul, add_neg_cancel] using
      (RatExpr.Eval.add he ((RatExpr.Eval.const (-1)).mul hf) :
        d.Eval (algebraMap k D) TwoGroupField.letter (x + algebraMap k D (-1) * x))
  have hsing := (RatExpr.eval_eq_zero_iff (TwoGroupField.letter : _ → D) hzero).mp rfl
  have hn := (isUnit_iff_rightNullity_eq_zero _).not.mp hsing
  have hsum := rightRank_add_rightNullity ((RatExpr.inv d).sysMat (TwoGroupField.letter : _ → D))
  simp only [Fintype.card_sum, Fintype.card_unit] at hsum
  have hModel : rightRank ((RatExpr.inv d).sysMat (TwoGroupField.letter : _ → D)) ≤
      Fintype.card d.Idx := by omega
  have hTensor := twoGroupTensorOrd_rank_le (RatExpr.pen (.inv d)) X Y
  have hRank := hTensor.trans (Nat.mul_le_mul_right (a * b) hModel)
  rw [rightRank_eq_rank] at hRank
  have hOrd : (flatMat (sysMatR (tensorLetters X Y) (.inv d))).rank ≤
      Fintype.card (Fin b × Fin a) * Fintype.card d.Idx := by
    simpa only [twoGroupTensorOrd, sysMatR, Matrix.rank_submatrix, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_comm] using hRank
  have hEval : d.Eval (algebraMap k _) (tensorLetters X Y) (u + algebraMap k _ (-1) * v) :=
    .add he' (.mul (.const _) hf')
  have hz := evalR_output_zero_of_rank hEval hOrd
  rwa [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at hz

end

end Counting
