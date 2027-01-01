module

public import SchubertCounting.Paper.CountingPerturbMatching
public import SchubertCounting.Paper.CountingPerturbValued
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Ring.GeomSum
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The block matching rule, the determinant

`M` is a scalar square over a valued field `K` with a unique least cost matching `σ₀` of cost
`δ`. Each nonzero entry `M i j` is replaced by `M i j B i j`, where `B i j` is an `h × h`
matrix of integral power series (`blockPert`, rows and columns indexed by `Fin h × ι`, the
block index second). Then `det M̃ / (det M)^h` is integral with reduction
`∏_j det B̄_{σ₀ j, j}` (`det_blockPert`).

Proof: every determinant term has value at least `h δ`, with equality only for
terms inside the blocks of `σ₀` (`nsmul_lt_blockCost`); those terms sum to
`sgn(σ₀)^h ∏ M_{σ₀ j, j}^h det B_{σ₀ j, j}` (`det_blockPart`), and
`sgn(σ₀) ∏ M_{σ₀ j, j} / det M` reduces to `1` (`val_det_sub_lt`).
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries LinearOrderedAddCommGroupWithTop Equiv

variable {K Γ₀ σ ι : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} [Fintype ι] [DecidableEq ι]

/-- The perturbed square `M̃`: block `(i, j)` is `M i j B i j`. -/
noncomputable def blockPert {h : ℕ} (M : Matrix ι ι K)
    (B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    Matrix (Fin h × ι) (Fin h × ι) (MvPowerSeries σ K) :=
  fun x y => C (M x.2 y.2) * B x.2 y.2 x.1 y.1

/-- The part of `M̃` in the blocks of the matching `σ₀`. -/
noncomputable def blockPart {h : ℕ} (M : Matrix ι ι K)
    (B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K))
    (σ₀ : Perm ι) : Matrix (Fin h × ι) (Fin h × ι) (MvPowerSeries σ K) :=
  fun x y => if x.2 = σ₀ y.2 then blockPert M B x y else 0

/-- The leading term of `det M`: `sgn(σ₀) ∏ M_{σ₀ j, j}`. -/
def leadTerm (M : Matrix ι ι K) (σ₀ : Perm ι) : K := (Perm.sign σ₀ : K) * ∏ j, M (σ₀ j) j

/-- Signs do not change values. -/
theorem val_sign (π : Perm ι) (x : K) : v ((Perm.sign π : K) * x) = v x := by
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h, AddValuation.map_neg]

/-- The value of the product along a matching is its cost. -/
theorem val_prod_eq_sum (M : Matrix ι ι K) (π : Perm ι) :
    v (∏ j, M (π j) j) = matchCost v M π := by
  rw [matchCost]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, AddValuation.map_mul, ih]

/-- **`det M` has value `δ`, and its difference from the leading term has larger value.** -/
theorem val_det_sub_lt {M : Matrix ι ι K} {σ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀) :
    matchCost v M σ₀ < v (M.det - leadTerm M σ₀) ∧ v M.det = matchCost v M σ₀ := by
  have hsplit : M.det - leadTerm M σ₀ =
      ∑ π ∈ univ.erase σ₀, (Perm.sign π : K) * ∏ j, M (π j) j := by
    rw [Matrix.det_apply', ← add_sum_erase _ _ (mem_univ σ₀), leadTerm, add_sub_cancel_left]
  have hlt : matchCost v M σ₀ < v (M.det - leadTerm M σ₀) := by
    rw [hsplit]
    refine AddValuation.map_lt_sum v hM.1 fun π hπ => ?_
    rw [val_sign, val_prod_eq_sum]
    exact hM.2 π (ne_of_mem_erase hπ)
  refine ⟨hlt, ?_⟩
  have hl : v (leadTerm M σ₀) = matchCost v M σ₀ := by rw [leadTerm, val_sign, val_prod_eq_sum]
  have : M.det = leadTerm M σ₀ + (M.det - leadTerm M σ₀) := by ring
  rw [this, AddValuation.map_add_eq_of_lt_left v (hl ▸ hlt), hl]

/-- A matrix with a unique least cost matching is nonsingular. -/
theorem det_ne_zero_of_unique {M : Matrix ι ι K} {σ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀) :
    M.det ≠ 0 := by
  intro h0
  have := (val_det_sub_lt hM).2
  rw [h0, AddValuation.map_zero] at this
  exact hM.1 this.symm

/-- The determinant of the part in the blocks of `σ₀`. -/
theorem det_blockPart {h : ℕ} (M : Matrix ι ι K)
    (B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) (σ₀ : Perm ι) :
    (blockPart M B σ₀).det = C (leadTerm M σ₀ ^ h) * ∏ j, (B (σ₀ j) j).det := by
  let e : Perm (Fin h × ι) := Equiv.prodCongrRight fun _ => σ₀
  have hsub : (blockPart M B σ₀).submatrix e id =
      Matrix.blockDiagonal fun j => (C (M (σ₀ j) j) : MvPowerSeries σ K) • B (σ₀ j) j := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.submatrix_apply, id, e, Equiv.prodCongrRight_apply, blockPart, blockPert,
      Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul, σ₀.injective.eq_iff]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  have hdet := Matrix.det_permute e (blockPart M B σ₀)
  rw [hsub, Matrix.det_blockDiagonal] at hdet
  have hs : (Perm.sign e : MvPowerSeries σ K) = C ((Perm.sign σ₀ : K) ^ h) := by
    simp only [e, Perm.sign_prodCongrRight, prod_const, card_univ, Fintype.card_fin]
    push_cast
    rw [map_pow, map_intCast]
  have hsq : (Perm.sign e : MvPowerSeries σ K) * (Perm.sign e : MvPowerSeries σ K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have : (blockPart M B σ₀).det =
      (Perm.sign e : MvPowerSeries σ K) *
        ∏ j, ((C (M (σ₀ j) j) : MvPowerSeries σ K) • B (σ₀ j) j).det := by
    rw [hdet, ← mul_assoc, hsq, one_mul]
  rw [this, hs]
  simp_rw [Matrix.det_smul, Fintype.card_fin]
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  simp only [leadTerm, mul_pow, map_mul, map_pow, map_prod, prod_pow]

omit [DecidableEq ι] in
/-- The scalar part of a determinant term of `M̃`. -/
theorem prod_blockPert {h : ℕ} (M : Matrix ι ι K)
    (B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) (π : Perm (Fin h × ι)) :
    ∏ x, blockPert M B (π x) x = C (∏ x, M (π x).2 x.2) * ∏ x, B (π x).2 x.2 (π x).1 x.1 := by
  rw [map_prod, ← prod_mul_distrib]; rfl

/-- `det M̃` minus the part in the blocks of `σ₀` is the sum of the terms leaving them. -/
theorem det_sub_blockPart {h : ℕ} (M : Matrix ι ι K)
    (B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) (σ₀ : Perm ι) :
    (blockPert M B).det - (blockPart M B σ₀).det =
      ∑ π ∈ univ.filter (fun π : Perm (Fin h × ι) => ∃ x, (π x).2 ≠ σ₀ x.2),
        (Perm.sign π : MvPowerSeries σ K) * ∏ x, blockPert M B (π x) x := by
  rw [Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with hπ
  · obtain ⟨x, hx⟩ := hπ
    have : ∏ y, blockPart M B σ₀ (π y) y = 0 :=
      prod_eq_zero (mem_univ x) (by simp [blockPart, hx])
    rw [this, mul_zero, sub_zero]
  · push Not at hπ
    have : ∏ y, blockPart M B σ₀ (π y) y = ∏ y, blockPert M B (π y) y :=
      prod_congr rfl fun y _ => by simp [blockPart, hπ y]
    rw [this, sub_self]

/-- If `v b < v a` then `a / b` has positive value. -/
theorem val_div_pos {a b : K} (h : v b < v a) : 0 < v (a / b) := by
  rw [AddValuation.map_div, LinearOrderedAddCommGroupWithTop.sub_pos]; exact Or.inl h

/-- If `v b ≤ v a` with `v b` finite then `a / b` is integral. -/
theorem val_div_nonneg {a b : K} (hb : v b ≠ ⊤) (h : v b ≤ v a) : 0 ≤ v (a / b) := by
  rw [AddValuation.map_div, ← (sub_self_eq_zero_iff_ne_top).2 hb]
  exact (sub_le_sub_iff_left_of_ne_top hb).2 h

/-- **`(lead / det M)^h` reduces to `1`.** -/
theorem val_lead_pow_sub_one {M : Matrix ι ι K} {σ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀)
    (h : ℕ) : 0 < v ((M.det ^ h)⁻¹ * leadTerm M σ₀ ^ h - 1) := by
  obtain ⟨hlt, hv⟩ := val_det_sub_lt hM
  have hD := det_ne_zero_of_unique hM
  set r := leadTerm M σ₀ / M.det
  have hr1 : 0 < v (r - 1) := by
    have : r - 1 = -((M.det - leadTerm M σ₀) / M.det) := by
      simp only [r]; field_simp; ring
    rw [this, AddValuation.map_neg]
    exact val_div_pos (hv ▸ hlt)
  have hr : 0 ≤ v r := val_div_nonneg (hv ▸ hM.1) (by
    rw [hv]; have := hlt.le
    have e : leadTerm M σ₀ = M.det - (M.det - leadTerm M σ₀) := by ring
    rw [e]; exact AddValuation.map_le_sub v (hv ▸ le_rfl) this)
  have e : (M.det ^ h)⁻¹ * leadTerm M σ₀ ^ h - 1 = (∑ k ∈ range h, r ^ k) * (r - 1) := by
    rw [geom_sum_mul]; simp only [r]; rw [div_pow]; field_simp
  rw [e, AddValuation.map_mul]
  have : 0 ≤ v (∑ k ∈ range h, r ^ k) := AddValuation.map_le_sum v fun k _ => by
    rw [AddValuation.map_pow]; exact nsmul_nonneg hr k
  exact lt_of_lt_of_le hr1 (le_add_of_nonneg_left this)

/-- **The block matching rule, determinant.** If `M` has a unique least cost matching `σ₀` and
the `B i j` are matrices of integral power series, then `det M̃ / (det M)^h` is integral and
reduces to `∏_j det B̄_{σ₀ j, j}`. -/
theorem det_blockPert {M : Matrix ι ι K} {σ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀) {h : ℕ}
    {B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ i j a b, B i j a b ∈ intSeries v σ) :
    C ((M.det ^ h)⁻¹) * (blockPert M B).det ∈ intSeries v σ ∧
      IsPosSeries v (C ((M.det ^ h)⁻¹) * (blockPert M B).det - ∏ j, (B (σ₀ j) j).det) := by
  have hBdet : ∀ i j, (B i j).det ∈ intSeries v σ := fun i j => by
    rw [Matrix.det_apply']
    refine Subring.sum_mem _ fun π _ => Subring.mul_mem _ (intCast_mem _ _) ?_
    exact Subring.prod_mem _ fun a _ => hB _ _ _ _
  have hprod : ∏ j, (B (σ₀ j) j).det ∈ intSeries v σ := Subring.prod_mem _ fun j _ => hBdet _ _
  have hD := det_ne_zero_of_unique hM
  have hv := (val_det_sub_lt hM).2
  have key : IsPosSeries v (C ((M.det ^ h)⁻¹) * (blockPert M B).det - ∏ j, (B (σ₀ j) j).det) := by
    have e : C ((M.det ^ h)⁻¹) * (blockPert M B).det - ∏ j, (B (σ₀ j) j).det =
        C ((M.det ^ h)⁻¹ * leadTerm M σ₀ ^ h - 1) * ∏ j, (B (σ₀ j) j).det +
        C ((M.det ^ h)⁻¹) * ((blockPert M B).det - (blockPart M B σ₀).det) := by
      rw [det_blockPart, map_sub, map_mul, map_one]; ring
    rw [e]
    refine ((isPosSeries_C (val_lead_pow_sub_one hM h)).mul_right hprod).add ?_
    rw [det_sub_blockPart, mul_sum]
    refine isPosSeries_sum _ fun π hπ => ?_
    have hπ' := (mem_filter.1 hπ).2
    rw [prod_blockPert, ← mul_assoc, ← mul_assoc, ← map_intCast (C : K →+* MvPowerSeries σ K),
      ← map_mul, ← map_mul]
    refine (isPosSeries_C ?_).mul_right (Subring.prod_mem _ fun x _ => hB _ _ _ _)
    have e2 : (M.det ^ h)⁻¹ * (Perm.sign π : K) * ∏ x, M (π x).2 x.2 =
        (Perm.sign π : K) * ((∏ x, M (π x).2 x.2) / M.det ^ h) := by ring
    rw [e2, val_sign]
    refine val_div_pos ?_
    · rw [AddValuation.map_pow, hv]
      have : v (∏ x, M (π x).2 x.2) = ∑ x, v (M (π x).2 x.2) := by
        induction (univ : Finset (Fin h × ι)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [prod_insert ha, sum_insert ha, AddValuation.map_mul, ih]
      rw [this]
      exact nsmul_lt_blockCost hM π hπ'
  refine ⟨?_, key⟩
  have := Subring.add_mem _ key.mem hprod
  rwa [sub_add_cancel] at this

end Counting
