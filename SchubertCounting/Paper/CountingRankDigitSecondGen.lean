module

public import SchubertCounting.Paper.CountingRankDigitSecondExpr
public import SchubertCounting.Paper.CountingRankStatementsB

/-!
# Generic values of the second pencil (for the second weight bound)

With generic second matrices `Y_f` of size `h` (constants `K = 𝕜(Y)`, `GenSecond`) and generic
first matrices `X_i` of size `ℓ`, the value of `H(Y)` at costs `(a, b)` is the image of the
polynomial matrix `secPoly B` in the entries of the `X_i` and `Y_f` under the weighted map
`X_{i,p,q} ↦ π^{a_i} X_{i,p,q}`, `Y_{f,p,q} ↦ π^{b_f} Y_{f,p,q}` (`eval_secondExpr_gen`): this is
rescaling all first and all second matrices independently.

Each entry of `secPoly B` has total degree at most `D + 1` when the words of the `B_f` have length
at most `D` (`totalDegree_secPoly_le`).
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial

variable {k : Type} [Field k] {r s : ℕ} {F : Type} {h ℓ : ℕ}

/-- The variables: entries of `r` generic first matrices of size `ℓ` and of the second matrices
`Y_f` of size `h`. -/
abbrev SVar (r ℓ : ℕ) (F : Type) (h : ℕ) : Type := GVar r ℓ ⊕ (F × Fin h × Fin h)

/-- The embedding of `𝕜[X, Y]` into `F_ℓ` over `K = 𝕜(Y)`. -/
noncomputable def secEmb : MvPolynomial (SVar r ℓ F h) k →+* GenField (GenSecond k F h) r ℓ :=
  (algebraMap (MvPolynomial (GVar r ℓ) (GenSecond k F h)) _).comp
    ((MvPolynomial.map (algebraMap (MvPolynomial (F × Fin h × Fin h) k) (GenSecond k F h))).comp
      (sumRingEquiv k (GVar r ℓ) (F × Fin h × Fin h)).toRingHom)

/-- The embedding of `𝕜[X, Y]` is injective. -/
theorem secEmb_injective :
    Function.Injective (secEmb (k := k) (r := r) (ℓ := ℓ) (F := F) (h := h)) := by
  rw [secEmb, RingHom.coe_comp, RingHom.coe_comp]
  exact (IsFractionRing.injective (MvPolynomial (GVar r ℓ) (GenSecond k F h))
    (GenField (GenSecond k F h) r ℓ)).comp
    ((MvPolynomial.map_injective _ (IsFractionRing.injective
      (MvPolynomial (F × Fin h × Fin h) k) (GenSecond k F h))).comp
        (sumRingEquiv k (GVar r ℓ) (F × Fin h × Fin h)).injective)

/-- `secEmb` on a first-matrix variable. -/
theorem secEmb_X_inl (v : GVar r ℓ) :
    secEmb (k := k) (F := F) (h := h) (X (.inl v)) =
      algebraMap (MvPolynomial (GVar r ℓ) (GenSecond k F h))
        (GenField (GenSecond k F h) r ℓ) (X v) := by
  simp [secEmb]

/-- `secEmb` on a second-matrix variable. -/
theorem secEmb_X_inr (y : F × Fin h × Fin h) :
    secEmb (k := k) (r := r) (ℓ := ℓ) (X (.inr y)) =
      algebraMap (MvPolynomial (GVar r ℓ) (GenSecond k F h)) (GenField (GenSecond k F h) r ℓ)
        (C (algebraMap (MvPolynomial (F × Fin h × Fin h) k) (GenSecond k F h) (X y))) := by
  simp [secEmb]

/-- `secEmb` on constants. -/
theorem secEmb_C (c : k) :
    secEmb (k := k) (r := r) (ℓ := ℓ) (F := F) (h := h) (C c) =
      algebraMap (MvPolynomial (GVar r ℓ) (GenSecond k F h)) (GenField (GenSecond k F h) r ℓ)
        (C (algebraMap k (GenSecond k F h) c)) := by
  simp only [secEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    sumRingEquiv_C, map_C]
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (F × Fin h × Fin h) k) (GenSecond k F h),
    MvPolynomial.algebraMap_eq]

/-- The weights at costs `(a, b)`. -/
def secWt (a : Fin r → ℤ) (b : F → ℤ) : SVar r ℓ F h → ℤ
  | .inl v => a v.1
  | .inr y => b y.1

/-- The generic first matrices with polynomial entries. -/
noncomputable def polyLetter (i : Fin r) : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) k) :=
  fun p q => X (.inl (i, p, q))

/-- **The polynomial value** of the second pencil at the generic matrices. -/
noncomputable def secPoly [Fintype F] (B : F → Matrix (Fin s) (Fin s) (NCPoly k r))
    (p q : Fin s × Fin h) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) k) :=
  ∑ f, ncEval (algebraMap k _) polyLetter (B f p.1 q.1) * diagonal fun _ => X (.inr (f, p.2, q.2))

/-- The weighted map at costs `(a, b)`, on matrices. -/
noncomputable def secMat (a : Fin r → ℤ) (b : F → ℤ) :
    Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) k) →+*
      Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond k F h) r ℓ)) :=
  (wtMap secEmb (secWt a b)).mapMatrix

private theorem lalg_apply (z : GenSecond k F h) :
    algebraMap (GenSecond k F h) (LaurentSeries (GenField (GenSecond k F h) r ℓ)) z =
      HahnSeries.C (algebraMap (MvPolynomial (GVar r ℓ) (GenSecond k F h))
        (GenField (GenSecond k F h) r ℓ) (C z)) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    IsScalarTower.algebraMap_apply (GenSecond k F h) (MvPolynomial (GVar r ℓ) (GenSecond k F h)),
    MvPolynomial.algebraMap_eq]

/-- The weighted evaluation fixes constants. -/
theorem secMat_algebraMap (a : Fin r → ℤ) (b : F → ℤ) (c : k) :
    secMat (ℓ := ℓ) a b (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) k)) c) =
      algebraMap (GenSecond k F h)
        (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond k F h) r ℓ)))
        (algebraMap k (GenSecond k F h) c) := by
  ext p q
  rw [secMat, RingHom.mapMatrix_apply, map_apply, algebraMap_matrix_apply,
    algebraMap_matrix_apply]
  split_ifs
  · rw [MvPolynomial.algebraMap_eq, wtMap, eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply,
      secEmb_C, lalg_apply]
  · rw [map_zero]

/-- The weighted evaluation of a polynomial letter is the generic letter. -/
theorem secMat_polyLetter (a : Fin r → ℤ) (b : F → ℤ) (i : Fin r) :
    secMat (k := k) (ℓ := ℓ) (h := h) a b (polyLetter i) = genLetter ℓ a (some i) := by
  ext p q
  simp [secMat, polyLetter, genLetter, wtMap, secWt, secEmb_X_inl]

/-- The letter `π` at the generic matrices has the two-sided inverse `π⁻¹ I_ℓ`. -/
noncomputable def piInvMat :
    Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond k F h) r ℓ)) :=
  diagonal fun _ => HahnSeries.single (-1) 1

/-- `π` and `π⁻¹ I_ℓ` are mutually inverse at the generic matrices. -/
theorem genLetter_none_mul (a : Fin r → ℤ) :
    genLetter (k := GenSecond k F h) ℓ a none * piInvMat = 1 ∧
      piInvMat * genLetter (k := GenSecond k F h) ℓ a none = 1 := by
  constructor <;>
  · rw [genLetter, piInvMat, diagonal_mul_diagonal, HahnSeries.single_mul_single, mul_one]
    norm_num

/-- The value of `π^b` at the generic matrices. -/
theorem piVal_genLetter (a : Fin r → ℤ) (b : ℤ) :
    piVal (genLetter (k := GenSecond k F h) ℓ a) piInvMat b =
      diagonal fun _ => HahnSeries.single b 1 := by
  unfold piVal
  split_ifs with hb
  · rw [genLetter, diagonal_pow]
    congr 1
    funext _
    rw [Pi.pow_apply, HahnSeries.single_pow, one_pow, nsmul_one, Int.toNat_of_nonneg hb]
  · rw [piInvMat, diagonal_pow]
    congr 1
    funext _
    rw [Pi.pow_apply, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg, mul_one,
      Int.toNat_of_nonneg (by omega), neg_neg]

/-- The weighted evaluation of a second-matrix variable. -/
theorem secMat_diag (a : Fin r → ℤ) (b : F → ℤ) (y : F × Fin h × Fin h) :
    secMat (k := k) (ℓ := ℓ) a b (diagonal fun _ => X (.inr y)) =
      (diagonal fun _ => HahnSeries.single (b y.1) 1) *
        algebraMap (GenSecond k F h) _ (rankGenSecond k h y.1 y.2.1 y.2.2) := by
  rw [secMat, RingHom.mapMatrix_apply, diagonal_map (map_zero (wtMap secEmb (secWt a b))),
    Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, diagonal_mul_diagonal]
  congr 1
  funext _
  rw [lalg_apply, HahnSeries.C_apply, HahnSeries.single_mul_single, one_mul, add_zero, wtMap,
    eval₂Hom_X', secEmb_X_inr]
  rfl

/-- **Generic values of the second pencil.** -/
theorem eval_secondExpr_gen [Fintype F] (P : OptData k r s F) (a : Fin r → ℤ)
    (p q : Fin s × Fin h) :
    RatExpr.Eval (algebraMap (GenSecond k F h)
        (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField (GenSecond k F h) r ℓ))))
      (genLetter ℓ a) (secondExpr P (rankGenSecond k h) p q) (secMat a P.b (secPoly P.B p q)) := by
  have := eval_exprSum (algebraMap (GenSecond k F h) _) (genLetter ℓ a) _ (fun f =>
    piVal (genLetter (k := GenSecond k F h) ℓ a) piInvMat (P.b f) *
      ncEval ((algebraMap (GenSecond k F h) _).comp (algebraMap k _))
        (fun i => genLetter ℓ a (some i)) (P.B f p.1 q.1) *
      algebraMap (GenSecond k F h) _ (rankGenSecond k h f p.2 q.2))
    (Finset.univ : Finset F).toList
    fun f _ => .mul (.mul (eval_piExpr _ (genLetter_none_mul a).1 (genLetter_none_mul a).2 _)
      (eval_ncExpr _ _ _)) (.const _)
  rw [Finset.sum_map_toList] at this
  convert this using 1
  · rfl
  simp only [secPoly, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : (secMat (k := k) (ℓ := ℓ) (h := h) a P.b).comp (algebraMap k _) =
      (algebraMap (GenSecond k F h) _).comp (algebraMap k _) :=
    RingHom.ext (secMat_algebraMap a P.b)
  have hX : (secMat (k := k) (ℓ := ℓ) (h := h) a P.b) ∘ polyLetter =
      fun i => genLetter ℓ a (some i) := funext (secMat_polyLetter a P.b)
  rw [map_mul, map_ncEval, hc, hX, secMat_diag, piVal_genLetter, ← mul_assoc]
  congr 1
  rw [← Matrix.scalar_apply]
  exact ((Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq).symm

private theorem alg_mul_apply (c : k) (M : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) k))
    (u v : Fin ℓ) :
    (algebraMap k (Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (SVar r ℓ F h) k)) c * M) u v =
      C c * M u v := by
  rw [← Algebra.smul_def, Matrix.smul_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Total degree of a product of polynomial letters. -/
theorem totalDegree_prod_polyLetter (w : List (Fin r)) (u v : Fin ℓ) :
    ((w.map (polyLetter (k := k) (F := F) (h := h))).prod u v).totalDegree ≤ w.length := by
  induction w generalizing u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil]
    split_ifs <;> simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [polyLetter, totalDegree_X, List.length_cons]
    have := ih t
    omega

/-- Total degree of a noncommutative polynomial at the polynomial letters. -/
theorem totalDegree_ncEval (p : NCPoly k r) {D : ℕ}
    (hD : ∀ w ∈ p.coeff.support, w.toList.length ≤ D) (u v : Fin ℓ) :
    (ncEval (algebraMap k _) (polyLetter (k := k) (F := F) (h := h)) p u v).totalDegree ≤ D := by
  rw [ncEval, Finsupp.sum, Matrix.sum_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun w hw => ?_)
  rw [alg_mul_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_prod_polyLetter _ u v).trans (hD w hw)

/-- The entries of `secPoly B` have total degree at most `D + 1`. -/
theorem totalDegree_secPoly_le [Fintype F] (B : F → Matrix (Fin s) (Fin s) (NCPoly k r)) {D : ℕ}
    (hD : ∀ f i j, ∀ w ∈ (B f i j).coeff.support, w.toList.length ≤ D) (p q : Fin s × Fin h)
    (u v : Fin ℓ) : (secPoly B p q u v).totalDegree ≤ D + 1 := by
  rw [secPoly, Matrix.sum_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  rw [mul_diagonal]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have := totalDegree_ncEval (ℓ := ℓ) (h := h) (F := F) _ (hD f p.1 q.1) u v
  omega

end CostChange

end Counting
