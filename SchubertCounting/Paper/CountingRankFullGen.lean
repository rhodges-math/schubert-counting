module

public import SchubertCounting.Paper.CountingRankDigitSecondGen

/-!
# Values of the second pencil at generic first matrices and given constants

Over a field `K ⊇ 𝕜` of constants, with `L = K(Y)` the field of rational functions in the entries
of second matrices of size `h`, the square `H(Y_c)` for constants `Y_c` over `L` evaluated at the
generic first matrices of size `ℓ` and costs `(a, b)` is the image of the polynomial matrix
`secPolyK B` under the weighted evaluation `X ↦ π^{a_i} X`, `Y_{f,p,q} ↦ π^{b_f} (Y_c)_{f,p,q}`
(`eval_secondExpr_at`). For the generic constants `Y_c = Y` the evaluation is injective
(`embAt_generic_injective`); for constants from `K` it is a specialization.
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial

variable {K : Type} [Field K] {r s : ℕ} {F : Type} {h ℓ : ℕ}

/-- The evaluation of `K[X, Y]` in `F_ℓ` over `L = K(Y)`: `X ↦ X` and
`Y_{f,p,q} ↦ (Y_c)_{f,p,q}`. -/
noncomputable def embAt (Yc : F → Matrix (Fin h) (Fin h) (GenSecond K F h)) :
    MvPolynomial (SVar r ℓ F h) K →+* GenField (GenSecond K F h) r ℓ :=
  eval₂Hom ((algebraMap (MvPolynomial (GVar r ℓ) (GenSecond K F h)) _).comp
      (C.comp (algebraMap K (GenSecond K F h))))
    (Sum.elim (fun v => algebraMap (MvPolynomial (GVar r ℓ) (GenSecond K F h)) _ (X v))
      fun y => algebraMap (MvPolynomial (GVar r ℓ) (GenSecond K F h)) _ (C (Yc y.1 y.2.1 y.2.2)))

/-- At the generic constants the evaluation is the embedding `secEmb`. -/
theorem embAt_generic :
    embAt (r := r) (ℓ := ℓ) (rankGenSecond K h (F := F)) = secEmb (k := K) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun v => ?_
  · rw [embAt, eval₂Hom_C, secEmb_C]
    rfl
  · rcases v with v | y
    · rw [embAt, eval₂Hom_X', secEmb_X_inl]
      rfl
    · rw [embAt, eval₂Hom_X', secEmb_X_inr]
      rfl

/-- At generic constants the evaluation is injective. -/
theorem embAt_generic_injective :
    Function.Injective (embAt (r := r) (ℓ := ℓ) (rankGenSecond K h (F := F))) := by
  rw [embAt_generic]
  exact secEmb_injective

variable {k : Type} [Field k] [Algebra k K]

/-- **The polynomial value** of the second pencil, with coefficients in `K`. -/
noncomputable def secPolyK [Fintype F] (B : F → Matrix (Fin s) (Fin s) (NCPoly k r))
    (p q : Fin s × Fin h) : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) K) :=
  ∑ f, ncEval (algebraMap k _) (polyLetter (k := K)) (B f p.1 q.1) *
    diagonal fun _ => X (.inr (f, p.2, q.2))

/-- The weighted evaluation at costs `(a, b)` and constants `Y_c`, on matrices. -/
noncomputable def wtAt (a : Fin r → ℤ) (b : F → ℤ)
    (Yc : F → Matrix (Fin h) (Fin h) (GenSecond K F h)) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) K) →+*
      Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond K F h) r ℓ)) :=
  (wtMap (embAt Yc) (secWt a b)).mapMatrix

private theorem lalgK_apply (z : GenSecond K F h) :
    algebraMap (GenSecond K F h) (LaurentSeries (GenField (GenSecond K F h) r ℓ)) z =
      HahnSeries.C (algebraMap (MvPolynomial (GVar r ℓ) (GenSecond K F h))
        (GenField (GenSecond K F h) r ℓ) (C z)) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    IsScalarTower.algebraMap_apply (GenSecond K F h) (MvPolynomial (GVar r ℓ) (GenSecond K F h)),
    MvPolynomial.algebraMap_eq]

/-- The weighted evaluation fixes constants. -/
theorem wtAt_algebraMap (a : Fin r → ℤ) (b : F → ℤ) (Yc : F → Matrix (Fin h) (Fin h) _) (c : k) :
    wtAt (ℓ := ℓ) a b Yc (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) K)) c) =
      algebraMap (GenSecond K F h)
        (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond K F h) r ℓ)))
        (algebraMap K (GenSecond K F h) (algebraMap k K c)) := by
  ext p q
  rw [wtAt, RingHom.mapMatrix_apply, map_apply, algebraMap_matrix_apply,
    algebraMap_matrix_apply]
  split_ifs
  · rw [IsScalarTower.algebraMap_apply k K (MvPolynomial (SVar r ℓ F h) K),
      MvPolynomial.algebraMap_eq, wtMap, eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
      embAt, eval₂Hom_C, lalgK_apply]
    rfl
  · rw [map_zero]

/-- The weighted evaluation of a polynomial letter. -/
theorem wtAt_polyLetter (a : Fin r → ℤ) (b : F → ℤ) (Yc : F → Matrix (Fin h) (Fin h) _)
    (i : Fin r) : wtAt (ℓ := ℓ) a b Yc (polyLetter (k := K) i) = genLetter ℓ a (some i) := by
  ext p q
  simp [wtAt, polyLetter, genLetter, wtMap, secWt, embAt]

/-- The weighted evaluation of a second-matrix variable. -/
theorem wtAt_diag (a : Fin r → ℤ) (b : F → ℤ) (Yc : F → Matrix (Fin h) (Fin h) _)
    (y : F × Fin h × Fin h) :
    wtAt (ℓ := ℓ) a b Yc (diagonal fun _ => X (.inr y)) =
      (diagonal fun _ => HahnSeries.single (b y.1) 1) *
        algebraMap (GenSecond K F h) _ (Yc y.1 y.2.1 y.2.2) := by
  rw [wtAt, RingHom.mapMatrix_apply, diagonal_map (map_zero (wtMap (embAt Yc) (secWt a b))),
    Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, diagonal_mul_diagonal]
  congr 1
  funext _
  rw [lalgK_apply, HahnSeries.C_apply, HahnSeries.single_mul_single, one_mul, add_zero, wtMap,
    eval₂Hom_X', embAt, eval₂Hom_X']
  rfl

/-- **Values at given constants.** At the generic first matrices of size `ℓ` and costs `a`, the
computations `secondExpr P Y_c` evaluate to the weighted evaluation of `secPolyK P.B`. -/
theorem eval_secondExpr_at [Fintype F] (P : OptData k r s F) (a : Fin r → ℤ)
    (Yc : F → Matrix (Fin h) (Fin h) (GenSecond K F h)) (p q : Fin s × Fin h)
    (hKL : ∀ c : k, algebraMap k (GenSecond K F h) c =
      algebraMap K (GenSecond K F h) (algebraMap k K c)) :
    RatExpr.Eval (algebraMap (GenSecond K F h)
        (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond K F h) r ℓ))))
      (genLetter ℓ a) (secondExpr P Yc p q) (wtAt a P.b Yc (secPolyK P.B p q)) := by
  have := eval_exprSum (algebraMap (GenSecond K F h) _) (genLetter ℓ a) _ (fun f =>
    piVal (genLetter (k := GenSecond K F h) ℓ a) piInvMat (P.b f) *
      ncEval ((algebraMap (GenSecond K F h) _).comp (algebraMap k _))
        (fun i => genLetter ℓ a (some i)) (P.B f p.1 q.1) *
      algebraMap (GenSecond K F h) _ (Yc f p.2 q.2))
    (Finset.univ : Finset F).toList
    fun f _ => .mul (.mul (eval_piExpr _ (genLetter_none_mul a).1 (genLetter_none_mul a).2 _)
      (eval_ncExpr _ _ _)) (.const _)
  rw [Finset.sum_map_toList] at this
  convert this using 1
  · rfl
  simp only [secPolyK, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : (wtAt (ℓ := ℓ) a P.b Yc).comp (algebraMap k _) =
      (algebraMap (GenSecond K F h) _).comp (algebraMap k _) :=
    RingHom.ext fun c => by rw [RingHom.comp_apply, wtAt_algebraMap, RingHom.comp_apply, hKL]
  have hX : (wtAt (ℓ := ℓ) a P.b Yc) ∘ polyLetter (k := K) = fun i => genLetter ℓ a (some i) :=
    funext (wtAt_polyLetter a P.b Yc)
  rw [map_mul, map_ncEval, hc, hX, wtAt_diag, piVal_genLetter, ← mul_assoc]
  congr 1
  rw [← Matrix.scalar_apply]
  exact ((Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq).symm

end CostChange

end Counting
