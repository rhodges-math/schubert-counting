module

public import SchubertCounting.Paper.CountingRankEvalRank

/-!
# Evaluating noncommutative polynomials, and bordering by a unit corner

Tools for the rank bound behind the order bound of the label test.

* `Counting.ncEvalHom`: evaluation of noncommutative polynomials (`Counting.ncEval`) as a ring
  homomorphism, when the constants commute with every element (`ncEvalHom_apply`). This holds in
  `𝔻` and in any `k`-algebra, such as `Mat_ℓ(K)`.
* `Counting.bordSchur M`: for a matrix `M` with rows and columns indexed by `Option`, the
  complement `M₁₁ - M₁₀ M₀₁` of the corner `M₀₀ = 1` (index `none`).
* `rightRank_le_bordSchur`: over a division ring, `rank M ≤ rank (bordSchur M) + 1`.
* `rank_bordSchur_add_le`: for blocks in `Mat_ℓ(K)`, flattened,
  `rank (bordSchur M) + ℓ ≤ rank M`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Hom

variable {k R : Type*} [Field k] [Ring R] {r : ℕ}

/-- Evaluation of noncommutative polynomials as a ring homomorphism: constants through `c`, the
letters at `X`, when every constant commutes with every element. -/
noncomputable def ncEvalHom (c : k →+* R) (X : Fin r → R) (hc : ∀ x y, Commute (c x) y) :
    NCPoly k r →+* R :=
  MonoidAlgebra.liftNCRingHom c (FreeMonoid.lift X) fun x _ => hc x _

/-- `ncEvalHom` is `ncEval`. -/
theorem ncEvalHom_apply (c : k →+* R) (X : Fin r → R) (hc : ∀ x y, Commute (c x) y)
    (p : NCPoly k r) : ncEvalHom c X hc p = ncEval c X p := by
  change (Finsupp.liftAddHom fun x => (AddMonoidHom.mulRight (FreeMonoid.lift X x)).comp
    (c : k →+ R)) p.coeff = _
  rw [Finsupp.liftAddHom_apply, ncEval]
  exact Finsupp.sum_congr fun w _ => by
    simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass, Function.comp_apply,
      AddMonoidHom.coe_mulRight, FreeMonoid.lift_apply]

/-- The value of a monomial. -/
theorem ncEvalHom_single (c : k →+* R) (X : Fin r → R) (hc : ∀ x y, Commute (c x) y)
    (w : FreeMonoid (Fin r)) (a : k) :
    ncEvalHom c X hc (MonoidAlgebra.single w a) = c a * (w.toList.map X).prod := by
  rw [ncEvalHom, MonoidAlgebra.liftNCRingHom_single, FreeMonoid.lift_apply]

/-- The constants of a `k`-algebra are central. -/
theorem algebraMap_commute (k R : Type*) [Field k] [Ring R] [Algebra k R] (x : k) (y : R) :
    Commute (algebraMap k R x) y :=
  Algebra.commutes x y

end Hom

section Border

variable {m n : Type*}

/-- The complement `M₁₁ - M₁₀ M₀₁` of the corner `M₀₀` (index `none`) of a bordered matrix. -/
def bordSchur {R : Type*} [Ring R] (M : Matrix (Option m) (Option n) R) : Matrix m n R :=
  Matrix.of fun i j => M (some i) (some j) - M (some i) none * M none (some j)

/-- The complement commutes with ring homomorphisms. -/
theorem bordSchur_map {R R' : Type*} [Ring R] [Ring R'] (φ : R →+* R')
    (M : Matrix (Option m) (Option n) R) : bordSchur (M.map φ) = (bordSchur M).map φ := by
  ext i j
  simp [bordSchur, map_sub, map_mul]

variable [Fintype n]

section Division

variable {D : Type*} [DivisionRing D]

/-- Extension of a column by the value `-M₀₁ g` at the corner. -/
private noncomputable def bordExt (M : Matrix (Option m) (Option n) D) :
    (n → D) →ₗ[Dᵐᵒᵖ] (Option n → D) where
  toFun g o := o.elim (-∑ j, M none (some j) * g j) g
  map_add' g g' := by
    funext o
    cases o <;> simp [mul_add, Finset.sum_add_distrib, add_comm]
  map_smul' c g := by
    funext o
    cases o <;> simp [MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

/-- **Bordering, division ring side**: with the corner `M₀₀ = 1`,
`rank M ≤ rank (M₁₁ - M₁₀ M₀₁) + 1`. -/
theorem rightRank_le_bordSchur (M : Matrix (Option m) (Option n) D) (h1 : M none none = 1) :
    rightRank M ≤ rightRank (bordSchur M) + 1 := by
  set T := bordExt M
  have hinj : Function.Injective T := fun g g' h => funext fun j => congrFun h (some j)
  have hmap : (rightKer (bordSchur M)).map T ≤ rightKer M := by
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_rightKer] at hg
    rw [mem_rightKer]
    funext o
    cases o with
    | none =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, h1, T, bordExt,
        LinearMap.coe_mk, AddHom.coe_mk, Option.elim, one_mul, Pi.zero_apply]
      abel
    | some i =>
      have := congrFun hg i
      simp only [Matrix.mulVec, dotProduct, bordSchur, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, T, bordExt, LinearMap.coe_mk,
        AddHom.coe_mk, Option.elim, Pi.zero_apply, mul_neg, Finset.mul_sum, ← mul_assoc]
      rw [← this]
      abel
  have hle : rightNullity (bordSchur M) ≤ rightNullity M := by
    rw [rightNullity, rightNullity,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective T hinj _)]
    exact Submodule.finrank_mono hmap
  have h2 := rightRank_add_rightNullity M
  have h3 := rightRank_add_rightNullity (bordSchur M)
  rw [Fintype.card_option] at h2
  omega

end Division

section Field

variable {K : Type*} [Field K] {ℓ : ℕ}

/-- A row of a flattened bordered matrix times a vector, split at the corner. -/
theorem flat_mulVec_option (M : Matrix (Option m) (Option n) (Matrix (Fin ℓ) (Fin ℓ) K))
    (f : Option n × Fin ℓ → K) (o : Option m) (a : Fin ℓ) :
    (flatMat M *ᵥ f) (o, a) = ∑ b, M o none a b * f (none, b) +
      ∑ j, ∑ b, M o (some j) a b * f (some j, b) := by
  simp only [Matrix.mulVec, dotProduct, flatMat, Fintype.sum_prod_type, Fintype.sum_option]

/-- **Bordering, matrix side**: for blocks in `Mat_ℓ(K)` with the corner `M₀₀ = 1`, the flattened
matrices satisfy `rank (M₁₁ - M₁₀ M₀₁) + ℓ ≤ rank M`. -/
theorem rank_bordSchur_add_le (M : Matrix (Option m) (Option n) (Matrix (Fin ℓ) (Fin ℓ) K))
    (h1 : M none none = 1) : (flatMat (bordSchur M)).rank + ℓ ≤ (flatMat M).rank := by
  classical
  set T : (Option n × Fin ℓ → K) →ₗ[K] (n × Fin ℓ → K) :=
    LinearMap.funLeft K K fun p => (some p.1, p.2)
  have hcorner : ∀ f ∈ LinearMap.ker (flatMat M).mulVecLin, ∀ a,
      f (none, a) = -∑ j, ∑ b, M none (some j) a b * f (some j, b) := by
    intro f hf a
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hf
    have := congrFun hf (none, a)
    rw [flat_mulVec_option, h1] at this
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Pi.zero_apply] at this
    linear_combination this
  have hmaps : ∀ f ∈ LinearMap.ker (flatMat M).mulVecLin,
      T f ∈ LinearMap.ker (flatMat (bordSchur M)).mulVecLin := by
    intro f hf
    have hc := hcorner f hf
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hf ⊢
    funext ⟨i, a⟩
    have := congrFun hf (some i, a)
    rw [flat_mulVec_option] at this
    simp only [Matrix.mulVec, dotProduct, flatMat, bordSchur, Matrix.of_apply, Matrix.sub_apply,
      Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type, T,
      LinearMap.funLeft_apply, Pi.zero_apply] at this ⊢
    simp only [hc, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib] at this
    have e : ∑ x, ∑ b, (∑ c, M (some i) none a c * M none (some x) c b) * f (some x, b) =
        ∑ c, ∑ x, ∑ b, M (some i) none a c * (M none (some x) c b * f (some x, b)) := by
      calc _ = ∑ x, ∑ c, ∑ b, M (some i) none a c * (M none (some x) c b * f (some x, b)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    linear_combination this - e
  have hinj : Function.Injective (T.restrict hmaps) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    have h0' : ∀ j b, f (some j, b) = 0 := fun j b => by
      have := congrArg (fun g : LinearMap.ker (flatMat (bordSchur M)).mulVecLin =>
        (g : n × Fin ℓ → K) (j, b)) h0
      simpa [T, LinearMap.restrict_apply] using this
    ext ⟨o, a⟩
    cases o with
    | none => simp [hcorner f hf a, h0']
    | some j => simp [h0']
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := LinearMap.finrank_range_add_finrank_ker (flatMat M).mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker (flatMat (bordSchur M)).mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin] at h2 h3
  simp only [← Matrix.finrank_range_mulVecLin]
  nlinarith

end Field

end Border

end Counting
