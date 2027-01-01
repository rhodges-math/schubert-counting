module

public import SchubertCounting.SkewFields.InverseRestart
public import SchubertCounting.SkewFields.InverseAlgebra

/-! # The series `r (1 - r)⁻¹`

Let `(u, M, v)` represent the coefficient function of `r ∈ k((F))`, with positive cycles,
positive pieces, `u v = 0` and `M_ℓ M_{ℓ⁻¹} = 0` (as for a full canonical representation of a
series supported above the identity). Then the return sums of `M` are the identity, so the
series matrix `B` with `B_w = M_w` satisfies `B (I - X) = I` for `X = ∑_ℓ M_ℓ [ℓ]`, and
`u B v = r`. For the restart transitions `N_ℓ = M_ℓ (I + v u)` the series matrix `Z` of
`SkewFields.LinRep.stackSeries` satisfies `Z (I - X (I + v u)) = I`, so the rank-one update gives
`u Z v = r (1 - r)⁻¹`. Hence `SkewFields.LinRep.geomRep` (start `u C_*`, transitions `N_ℓ C_ℓ`,
terminal column `v`, then the reduction filter) represents `r (1 - r)⁻¹`
(`SkewFields.LinRep.wordCoeff_geom`), with positive cycles.
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Matrix FreeGroup

namespace LinRep

variable {K ι σ : Type*} [Field K] [DecidableEq ι] [Fintype ι] [Fintype σ] [DecidableEq σ]
  [LinearOrder ι] {a : ι → ℤ} (R : LinRep K (ι × Bool) σ)

omit [LinearOrder ι] in
/-- With `M_ℓ M_{ℓ⁻¹} = 0`, every iterate of the stack recursion after the first is the identity. -/
theorem stackIter_succ_eq_one (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0) (t : ℕ) :
    R.stackIter (t + 1) = fun _ => 1 := by
  induction t with
  | zero => funext h; simp [stackIter, stackStep]
  | succ t ih =>
    funext h
    rw [show R.stackIter (t + 1 + 1) = R.stackStep (R.stackIter (t + 1)) from rfl, ih, stackStep]
    simp [hMM]

omit [LinearOrder ι] in
/-- With `M_ℓ M_{ℓ⁻¹} = 0`, the return sums are the identity. -/
theorem stackMat_eq_one (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0) :
    R.stackMat = fun _ => 1 := by
  rw [stackMat]
  rcases hn : Fintype.card (σ × σ) with _ | n
  · have : IsEmpty σ := by
      rw [Fintype.card_eq_zero_iff] at hn
      exact ⟨fun i => hn.elim (i, i)⟩
    funext h; exact Matrix.ext fun i => isEmptyElim i
  · exact R.stackIter_succ_eq_one hMM n

omit [LinearOrder ι] [DecidableEq ι] [Fintype ι] in
/-- The value of a collected representation at `w` is `s · (Z_w e)`. -/
theorem eval_collect_vec (C : Option (ι × Bool) → Matrix σ σ K) (s e : σ → K) (w : Word ι) :
    (R.collect C s e).eval w = s ⬝ᵥ (R.stackProd C w *ᵥ e) := by
  rw [eval, collect, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

/-- The row `u` as a matrix over `k((F))`. -/
def rowS (u : σ → K) : Matrix Unit σ (SeriesField K ι a) := Matrix.of fun _ i => MNSeries.C (u i)

/-- The column `v` as a matrix over `k((F))`. -/
def colS (v : σ → K) : Matrix σ Unit (SeriesField K ι a) := Matrix.of fun i _ => MNSeries.C (v i)

/-- The entry `u Z v`. -/
def uZv (u v : σ → K) (Z : Matrix σ σ (SeriesField K ι a)) : SeriesField K ι a :=
  (rowS u * Z * colS v : Matrix Unit Unit (SeriesField K ι a)) () ()

omit [DecidableEq ι] [DecidableEq σ] in
/-- The coefficients of `u Z v` are `∑ⱼ (∑ᵢ uᵢ (Zᵢⱼ)_g) vⱼ`. -/
theorem coeff_row_mul_col (u v : σ → K) (Z : Matrix σ σ (SeriesField K ι a))
    (g : CostGroup ι a) :
    (uZv u v Z).coeff g = ∑ j, (∑ i, u i * (Z i j).coeff g) * v j := by
  simp only [uZv, Matrix.mul_apply, rowS, colS, of_apply, coeff_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show (MNSeries.C (v j) : SeriesField K ι a) = MNSeries.single 1 (v j) from rfl,
    MNSeries.coeff_mul_single, inv_one, mul_one,
    show (MNSeries.C (u i) : SeriesField K ι a) = MNSeries.single 1 (u i) from rfl,
    MNSeries.coeff_single_mul, inv_one, one_mul]

omit [Fintype σ] [DecidableEq σ] in
/-- A coefficient of a series is the value of its coefficient function at the reduced word. -/
theorem coeff_eq_wordCoeff (f : SeriesField K ι a) (g : CostGroup ι a) :
    f.coeff g = (CentralCoeffs.free K a).wordCoeff f ((costProj a).π g).toWord := by
  rw [wordCoeff_free, ite_eq_left isReduced_toWord, wordElt_toWord]

/-- The coefficient function of `u Z v` for `Z = stackSeries`. -/
theorem wordCoeff_row_stackSeries_col (hc : R.PositiveCycles a) :
    (CentralCoeffs.free K a).wordCoeff (uZv R.start R.term (R.stackSeries hc)) =
      (filter (R.collect R.stackMat R.start R.term)).eval := by
  classical
  funext w
  rw [eval_filter, wordCoeff_free]
  by_cases hw : FreeGroup.IsReduced w
  · rw [ite_eq_left hw, ite_eq_left hw, coeff_row_mul_col, eval_collect_vec]
    simp only [coeff_stackSeries, wordElt, (costProj a).π_σ, toWord_mk, hw.reduce_eq,
      dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [ite_eq_right hw, ite_eq_right hw]

omit [DecidableEq ι] in
/-- The letter matrix of the restart transitions is `X (I + v u)`. -/
theorem letterMat_restart :
    R.restart.letterMat a = R.letterMat a * (1 + colS R.term * rowS R.start) := by
  refine Matrix.ext fun i j => ?_
  have hW : ∀ m, (1 + colS (a := a) R.term * rowS R.start : Matrix σ σ (SeriesField K ι a)) m j =
      MNSeries.C ((1 + vecMulVec R.term R.start) m j) := fun m => by
    simp only [Matrix.add_apply, Matrix.mul_apply, colS, rowS, of_apply, Finset.univ_unique,
      Finset.sum_singleton, vecMulVec_apply, _root_.map_add, _root_.map_mul, Matrix.one_apply]
    split_ifs <;> simp
  simp only [letterMat, restart, Matrix.mul_apply, hW, Finset.sum_mul, mul_assoc, ← _root_.map_mul,
    map_sum, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] [DecidableEq σ] in
/-- With `u v = 0`, the product of the row `u` and the column `v` over `k((F))` is zero. -/
theorem row_mul_col (huv : R.start ⬝ᵥ R.term = 0) :
    (rowS (a := a) R.start * colS (a := a) R.term : Matrix Unit Unit (SeriesField K ι a)) = 0 := by
  ext x y
  simp only [Matrix.mul_apply, rowS, colS, of_apply, Matrix.zero_apply, ← _root_.map_mul, ← map_sum]
  rw [show (∑ x, R.start x * R.term x) = 0 from huv, _root_.map_zero]

/-- **The series `r (1 - r)⁻¹`**: the collected restart representation represents it. -/
theorem wordCoeff_geom (hc : R.PositiveCycles a) (hp : R.PositivePieces a)
    (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0) (huv : R.start ⬝ᵥ R.term = 0)
    {r : SeriesField K ι a} (hr : (CentralCoeffs.free K a).wordCoeff r = R.eval) :
    (CentralCoeffs.free K a).wordCoeff (r * (1 - r)⁻¹) =
      (filter (R.restart.collect R.restart.stackMat R.start R.term)).eval := by
  have hc' := R.positiveCycles_restart hc hp
  have hB := R.stackSeries_mul hc
  have hZ := R.restart.stackSeries_mul hc'
  rw [letterMat_restart] at hZ
  have hrB : uZv R.start R.term (R.stackSeries hc) = r := by
    refine MNSeries.coeff_injective (funext fun g => ?_)
    rw [coeff_eq_wordCoeff, coeff_eq_wordCoeff r, wordCoeff_row_stackSeries_col, hr,
      eval_filter, ite_eq_left isReduced_toWord, R.stackMat_eq_one hMM]
    simp only [collect, eval, mat, vecMul_one, mul_one]
  have hr1 : r ≠ 1 := by
    intro h
    have := congrArg (fun f : SeriesField K ι a => f.coeff 1) h
    simp only [MNSeries.coeff_one_one] at this
    rw [coeff_eq_wordCoeff, hr, _root_.map_one, toWord_one, eval, mat_nil, one_mulVec, huv]
      at this
    exact zero_ne_one this
  have key := rankOne_update hB hZ (R.row_mul_col huv)
    (by change uZv _ _ _ ≠ 1; rw [hrB]; exact hr1)
  change uZv _ _ _ = uZv _ _ _ * (1 - uZv _ _ _)⁻¹ at key
  rw [hrB] at key
  rw [← key, show R.start = R.restart.start from rfl, show R.term = R.restart.term from rfl,
    R.restart.wordCoeff_row_stackSeries_col hc']

/-- The representation of `r (1 - r)⁻¹` before the reduction filter. -/
def geomRep : LinRep K (ι × Bool) σ := R.restart.collect R.restart.stackMat R.start R.term

/-- With positive cycles and positive pieces, the representation of `r (1 - r)⁻¹` has positive
cycles. -/
theorem positiveCycles_geomRep (hc : R.PositiveCycles a) (hp : R.PositivePieces a) :
    R.geomRep.PositiveCycles a :=
  R.restart.positiveCycles_collect (R.positiveCycles_restart hc hp) _ _ _

end LinRep

end SkewFields
