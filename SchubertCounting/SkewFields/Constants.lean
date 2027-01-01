module

public import SchubertCounting.SkewFields.OrderChange

/-! # Extension of the field of constants

For a field extension `k ⊆ K`, ranks, definedness and
identities of rational expressions over `k` are the same in `k((F))` and in `K((F))`, for each
order. The proof uses the coefficientwise inclusion `k((F)) → K((F))`
(`SkewFields.extendConst`), a homomorphism of division rings. Ranks are preserved by any
homomorphism of division rings (`SkewFields.rightNullity_map_ringHom`), so the invertibility
conditions of an expression agree (`SkewFields.exists_eval_extend_iff`), and values correspond
(`SkewFields.eval_extendConst`).
-/

@[expose] public section

namespace SkewFields

open Matrix

section Hom

variable {E E' : Type*} [DivisionRing E] [DivisionRing E'] {m n : Type*} [Fintype n]

/-- Ranks are preserved by a homomorphism of division rings. -/
theorem rightNullity_map_ringHom (ψ : E →+* E') (A : Matrix m n E) :
    rightNullity (A.map ψ) = rightNullity A := by
  have h1 := rightNullity_map_ringEquiv ψ.rangeRestrictFieldEquiv A
  have h2 := rightNullity_map_subtype ψ.fieldRange (A.map ψ.rangeRestrictFieldEquiv)
  rw [Matrix.map_map] at h2
  have hc : ((↑) : ψ.fieldRange → E') ∘ ψ.rangeRestrictFieldEquiv = ψ :=
    funext fun x => ψ.rangeRestrictFieldEquiv_apply_coe x
  rw [hc] at h2
  rw [h2, h1]

/-- A square matrix is invertible exactly when its image under a homomorphism of division rings is.
-/
theorem isUnit_map_iff [DecidableEq n] (ψ : E →+* E') (A : Matrix n n E) :
    IsUnit (A.map ψ) ↔ IsUnit A := by
  rw [isUnit_iff_rightNullity_eq_zero, isUnit_iff_rightNullity_eq_zero, rightNullity_map_ringHom]

end Hom

namespace MNSeries

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {R S : Type*} [Ring R] [Ring S]

/-- Applying a ring homomorphism to the coefficients. -/
def mapCoeff (φ : R →+* S) (f : MNSeries G R) : MNSeries G S :=
  ⟨fun g => φ (f.coeff g), f.isPWO_support.mono fun g hg h0 =>
    Function.mem_support.mp hg (by simp only [h0, map_zero])⟩

omit [Group G] [MulLeftMono G] [MulRightMono G] in
/-- The coefficients of `mapCoeff φ f` are the images under `φ` of the coefficients of `f`. -/
theorem coeff_mapCoeff (φ : R →+* S) (f : MNSeries G R) (g : G) :
    (mapCoeff φ f).coeff g = φ (f.coeff g) := rfl

/-- Applying a ring homomorphism to the coefficients, as a ring homomorphism. -/
noncomputable def mapCoeffHom (φ : R →+* S) : MNSeries G R →+* MNSeries G S where
  toFun := mapCoeff φ
  map_one' := by
    ext g
    rw [coeff_mapCoeff, coeff_one, coeff_one]
    split_ifs <;> simp
  map_mul' f h := by
    ext a
    rw [coeff_mapCoeff, coeff_mul, coeff_mul]
    exact φ.toAddMonoidHom.map_finsum (finite_mulTerms f h a) |>.trans (by
      simp [coeff_mapCoeff])
  map_zero' := by ext g; simp [coeff_mapCoeff]
  map_add' f h := by ext g; simp [coeff_mapCoeff]

/-- The coefficients of `mapCoeffHom φ f` are the images under `φ` of the coefficients of `f`. -/
theorem coeff_mapCoeffHom (φ : R →+* S) (f : MNSeries G R) (g : G) :
    (mapCoeffHom φ f).coeff g = φ (f.coeff g) := rfl

end MNSeries

section Extension

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [LinearOrder ι] [WellFoundedLT ι]

/-- The coefficientwise inclusion `k((F)) → K((F))` at costs `a`. -/
noncomputable def extendConst (a : ι → ℤ) : SeriesField k ι a →+* SeriesField K ι a :=
  MNSeries.mapCoeffHom (algebraMap k K)

/-- The inclusion `k((F)) → K((F))` maps constants of `k` to the same constants of `K`. -/
theorem extendConst_algebraMap (a : ι → ℤ) (c : k) :
    extendConst a (algebraMap k (SeriesField k ι a) c) =
      algebraMap K (SeriesField K ι a) (algebraMap k K c) := by
  ext g
  simp only [extendConst, MNSeries.coeff_mapCoeffHom, MNSeries.algebraMap_apply,
    MNSeries.coeff_single]
  split_ifs <;> simp

/-- The inclusion `k((F)) → K((F))` maps each letter `Uᵢ` to `Uᵢ`. -/
theorem extendConst_U (a : ι → ℤ) (i : ι) :
    extendConst a (SeriesField.U (k := k) a i) = SeriesField.U (k := K) a i := by
  ext g
  simp only [extendConst, MNSeries.coeff_mapCoeffHom, U_eq_of, MNSeries.of_apply,
    MNSeries.coeff_single]
  split_ifs <;> simp

/-- Values of rational expressions over `k` correspond under the inclusion. -/
theorem eval_extendConst {a : ι → ℤ} {e : RatExpr k ι} {x : SeriesField k ι a}
    (h : e.Eval (algebraMap k _) (SeriesField.U a) x) :
    e.Eval (fun r => algebraMap K (SeriesField K ι a) (algebraMap k K r)) (SeriesField.U a)
      (extendConst a x) := by
  have := h.map (extendConst (K := K) a)
  have hc : (fun r => extendConst (K := K) a (algebraMap k (SeriesField k ι a) r)) =
      fun r => algebraMap K (SeriesField K ι a) (algebraMap k K r) :=
    funext (extendConst_algebraMap a)
  have hX : (fun i => extendConst (K := K) a (SeriesField.U (k := k) a i)) = SeriesField.U a :=
    funext (extendConst_U a)
  simpa only [Function.comp_def, hc, hX] using this

/-- Ranks are preserved on extending the constants. -/
theorem rightNullity_map_extendConst {m n : Type*} [Fintype n] (a : ι → ℤ)
    (A : Matrix m n (SeriesField k ι a)) :
    rightNullity (A.map (extendConst (K := K) a)) = rightNullity A :=
  rightNullity_map_ringHom _ A

/-- `K((F))` as a `k`-algebra through `K`. -/
noncomputable abbrev extendAlgebra (a : ι → ℤ) : Algebra k (SeriesField K ι a) :=
  ((algebraMap K (SeriesField K ι a)).comp (algebraMap k K)).toAlgebra' fun c x =>
    Algebra.commutes (algebraMap k K c) x

/-- An expression over `k` is defined over `K` exactly when it is defined over `k`. -/
theorem exists_eval_extend_iff [Fintype ι] (a : ι → ℤ) (e : RatExpr k ι) :
    (∃ y, e.Eval (fun r => algebraMap K (SeriesField K ι a) (algebraMap k K r))
      (SeriesField.U a) y) ↔
      ∃ x, e.Eval (algebraMap k (SeriesField k ι a)) (SeriesField.U a) x := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ⟨_, eval_extendConst hx⟩⟩
  let _ := extendAlgebra (k := k) (K := K) a
  have hpen : ∀ {n : Type} [Fintype n] [DecidableEq n] (B : Option ι → Matrix n n k),
      IsUnit (evalPencil B (SeriesField.U (k := K) a)) ↔
        IsUnit (evalPencil B (SeriesField.U (k := k) a)) := by
    intro n _ _ B
    have : evalPencil B (SeriesField.U (k := K) a) =
        (evalPencil B (SeriesField.U (k := k) a)).map (extendConst a) := by
      refine Matrix.ext fun x y => ?_
      simp only [evalPencil, Matrix.of_apply, Matrix.map_apply, map_add, map_sum, map_mul,
        extendConst_algebraMap, extendConst_U]
      rfl
    rw [this, isUnit_map_iff]
  have hgood : ∀ e : RatExpr k ι, RatExpr.Good (SeriesField.U (k := K) a) e ↔
      RatExpr.Good (SeriesField.U (k := k) a) e := by
    intro e
    induction e with
    | const _ => exact Iff.rfl
    | letter _ => exact Iff.rfl
    | add f g ihf ihg => exact and_congr ihf ihg
    | mul f g ihf ihg => exact and_congr ihf ihg
    | inv f ih => exact and_congr ih (hpen (RatExpr.pen (RatExpr.inv f)))
  exact (RatExpr.exists_eval_iff_good _ e).mpr
    ((hgood e).mp ((RatExpr.exists_eval_iff_good _ e).mp h))

end Extension

end SkewFields
