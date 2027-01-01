module

public import SchubertCounting.Paper.CountingGaussTransferWeight
public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.WithTopology

/-!
# A weighted tie produces a root of the assigned value

After a split polynomial is written as a product of linear factors, its
Gauss value is locally affine at a cost which is different from every root
value. A tie between terms of distinct degrees would force two different
slopes for the same affine function.
-/

@[expose] public section

namespace Counting

open Polynomial Filter Set
open scoped Polynomial Topology

variable {K : Type*} [Field K]

/-- The cost on univariate monomials: `X ^ m` costs `m • h`. -/
def oneVariableCost (h : ℝ) : (Unit →₀ ℕ) →+ ℝ where
  toFun m := m () • h
  map_zero' := by simp
  map_add' m n := by rw [add_apply, add_nsmul]

/-- The Gauss valuation on a univariate polynomial at the given cost. -/
noncomputable def polynomialGaussVal (ν : AddValuation K (WithTop ℝ)) (h : ℝ) :
    AddValuation K[X] (WithTop ℝ) :=
  (weightedGaussVal ν (oneVariableCost h)).comap
    (MvPolynomial.uniqueAlgEquiv K Unit).symm.toRingHom

/-- Being a lower bound for the univariate value means bounding every term. -/
theorem le_polynomialGaussVal_iff (ν : AddValuation K (WithTop ℝ)) (h : ℝ)
    (p : K[X]) (a : WithTop ℝ) :
    a ≤ polynomialGaussVal ν h p ↔ ∀ j : ℕ, a ≤ ν (p.coeff j) + ↑((j : ℝ) * h) := by
  change a ≤ weightedGauss ν (oneVariableCost h) ((MvPolynomial.uniqueAlgEquiv K Unit).symm p) ↔ _
  rw [le_weightedGauss_iff]
  have he (m : Unit →₀ ℕ) :
      weightedTerm ν (oneVariableCost h) ((MvPolynomial.uniqueAlgEquiv K Unit).symm p) m =
        ν (p.coeff (m ())) + ↑(((m () : ℕ) : ℝ) * h) := by
    rw [weightedTerm, MvPolynomial.coeff_uniqueAlgEquiv_symm]
    change ν (p.coeff (m ())) + ↑(m () • h) = _
    rw [nsmul_eq_mul]
  constructor
  · intro hle j
    simpa only [he, Finsupp.single_eq_same] using hle (Finsupp.single () j)
  · intro hle m
    rw [he]
    exact hle (m ())

/-- A coefficient term bounds the univariate Gauss value above. -/
theorem polynomialGaussVal_le_term (ν : AddValuation K (WithTop ℝ)) (h : ℝ)
    (p : K[X]) (i : ℕ) : polynomialGaussVal ν h p ≤ ν (p.coeff i) + ↑((i : ℝ) * h) :=
  (le_polynomialGaussVal_iff ν h p _).mp le_rfl i

/-- The Gauss valuation of a constant polynomial is the valuation of the constant. -/
@[simp] theorem polynomialGaussVal_C (ν : AddValuation K (WithTop ℝ)) (h : ℝ) (a : K) :
    polynomialGaussVal ν h (Polynomial.C a) = ν a := by
  refine le_antisymm ?_ ((le_polynomialGaussVal_iff ν h _ _).mpr fun j => ?_)
  · simpa using polynomialGaussVal_le_term ν h (Polynomial.C a) 0
  · by_cases hj : j = 0
    · subst j
      simp
    · simp [coeff_C_of_ne_zero hj]

/-- The value of a linear factor is the lesser of the cost and the root value. -/
theorem polynomialGaussVal_X_sub_C (ν : AddValuation K (WithTop ℝ)) (h : ℝ) (a : K) :
    polynomialGaussVal ν h (Polynomial.X - Polynomial.C a) = min (↑h) (ν a) := by
  refine le_antisymm (le_min ?_ ?_) ((le_polynomialGaussVal_iff ν h _ _).mpr fun j => ?_)
  · have h₁ := polynomialGaussVal_le_term ν h (Polynomial.X - Polynomial.C a) 1
    rwa [Polynomial.coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero,
      ν.map_one, Nat.cast_one, one_mul, zero_add] at h₁
  · have h₀ := polynomialGaussVal_le_term ν h (Polynomial.X - Polynomial.C a) 0
    rwa [Polynomial.coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, ν.map_neg,
      Nat.cast_zero, zero_mul, WithTop.coe_zero, add_zero] at h₀
  · by_cases h₀ : j = 0
    · subst j
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, ν.map_neg, Nat.cast_zero,
        zero_mul, WithTop.coe_zero, add_zero]
      exact min_le_right _ _
    by_cases h₁ : j = 1
    · subst j
      simp only [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, ν.map_one,
        Nat.cast_one, one_mul, zero_add]
      exact min_le_left _ _
    simp [coeff_X, coeff_C_of_ne_zero h₀, h₁]

private theorem polynomialGaussVal_linear_affine (ν : AddValuation K (WithTop ℝ))
    (W : ℝ) (z : K) (hz : ν z ≠ ↑W) :
    ∃ a b : ℝ, ∀ᶠ h : ℝ in 𝓝 W,
      polynomialGaussVal ν h (Polynomial.X - Polynomial.C z) = ↑(a * h + b) := by
  cases hv : ν z with
  | top =>
      exact ⟨1, 0, Eventually.of_forall (fun h => by simp [polynomialGaussVal_X_sub_C, hv])⟩
  | coe v =>
      have hne : v ≠ W := fun h => hz (hv.trans (congrArg WithTop.some h))
      rcases lt_or_gt_of_ne hne with hvW | hWv
      · refine ⟨0, v, ?_⟩
        filter_upwards [eventually_gt_nhds hvW] with h hm
        rw [polynomialGaussVal_X_sub_C, hv, min_eq_right (WithTop.coe_le_coe.mpr hm.le),
          zero_mul, zero_add]
      · refine ⟨1, 0, ?_⟩
        filter_upwards [eventually_lt_nhds hWv] with h hm
        rw [polynomialGaussVal_X_sub_C, hv, min_eq_left (WithTop.coe_le_coe.mpr hm.le),
          one_mul, add_zero]

private theorem polynomialGaussVal_prod_affine (ν : AddValuation K (WithTop ℝ))
    (W : ℝ) (m : Multiset K) (hm : ∀ z ∈ m, ν z ≠ ↑W) :
    ∃ a b : ℝ, ∀ᶠ h : ℝ in 𝓝 W,
      polynomialGaussVal ν h (m.map fun z => Polynomial.X - Polynomial.C z).prod =
        ↑(a * h + b) := by
  induction m using Multiset.induction_on with
  | empty =>
      exact ⟨0, 0, Eventually.of_forall fun _ => by simp⟩
  | cons z m ih =>
      obtain ⟨a, b, h₁⟩ := ih (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
      obtain ⟨c, d, h₂⟩ :=
        polynomialGaussVal_linear_affine ν W z (hm z (Multiset.mem_cons_self _ _))
      refine ⟨c + a, d + b, ?_⟩
      filter_upwards [h₁, h₂] with h hh₁ hh₂
      rw [Multiset.map_cons, Multiset.prod_cons, AddValuation.map_mul, hh₂, hh₁,
        ← WithTop.coe_add, WithTop.coe_inj]
      ring

private theorem polynomialGaussVal_split_affine (ν : AddValuation K (WithTop ℝ))
    (W : ℝ) (p : K[X]) (hp : p ≠ 0) (hs : p.Splits) (hn : ∀ z ∈ p.roots, ν z ≠ ↑W) :
    ∃ a b : ℝ, ∀ᶠ h : ℝ in 𝓝 W, polynomialGaussVal ν h p = ↑(a * h + b) := by
  obtain ⟨a, b, h⟩ := polynomialGaussVal_prod_affine ν W p.roots hn
  refine ⟨a, val0 ν p.leadingCoeff + b, ?_⟩
  filter_upwards [h] with h hh
  conv_lhs => rw [hs.eq_prod_roots]
  rw [AddValuation.map_mul, polynomialGaussVal_C, hh,
    ← coe_val0 ν (leadingCoeff_ne_zero.mpr hp), ← WithTop.coe_add, WithTop.coe_inj]
  ring

/-- If two different degrees attain the least weighted value of a split
polynomial, it has a root of the assigned value. -/
theorem exists_root_of_polynomialGaussVal_tie (ν : AddValuation K (WithTop ℝ))
    (W : ℝ) (p : K[X]) (hp : p ≠ 0) (hs : p.Splits)
    {i j : ℕ} (hij : i ≠ j)
    (hi : polynomialGaussVal ν W p = ν (p.coeff i) + ↑((i : ℝ) * W))
    (hj : polynomialGaussVal ν W p = ν (p.coeff j) + ↑((j : ℝ) * W)) :
    ∃ z ∈ p.roots, ν z = ↑W := by
  by_contra! hn
  obtain ⟨a, b, h⟩ := polynomialGaussVal_split_affine ν W p hp hs hn
  obtain ⟨l, r, hW, hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  let L := (l + W) / 2
  let R := (W + r) / 2
  have hLW : L < W := by dsimp [L]; linarith [hW.1]
  have hWR : W < R := by dsimp [R]; linarith [hW.2]
  have hL : L ∈ Ioo l r := by
    constructor
    · dsimp [L]
      linarith [hW.1]
    · exact hLW.trans hW.2
  have hR : R ∈ Ioo l r := by
    constructor
    · exact hW.1.trans hWR
    · dsimp [R]
      linarith [hW.2]
  have eqSlope (k : ℕ)
      (hk : polynomialGaussVal ν W p = ν (p.coeff k) + ↑((k : ℝ) * W)) :
      (k : ℝ) = a := by
    have heW : polynomialGaussVal ν W p = ↑(a * W + b) := hr hW
    have hne : p.coeff k ≠ 0 := by
      intro hzero
      rw [hzero, ν.map_zero, WithTop.top_add, heW] at hk
      exact WithTop.coe_ne_top hk
    have hkW : a * W + b = val0 ν (p.coeff k) + k * W := by
      rw [heW, ← coe_val0 ν hne, ← WithTop.coe_add, WithTop.coe_inj] at hk
      exact hk
    have hbound (s : ℝ) (hs : s ∈ Ioo l r) :
        a * s + b ≤ val0 ν (p.coeff k) + k * s := by
      have hh := polynomialGaussVal_le_term ν s p k
      have he : polynomialGaussVal ν s p = ↑(a * s + b) := hr hs
      rwa [he, ← coe_val0 ν hne, ← WithTop.coe_add, WithTop.coe_le_coe] at hh
    apply le_antisymm
    · by_contra! hka
      nlinarith [hbound L hL, mul_pos (sub_pos.mpr hka) (sub_pos.mpr hLW)]
    · by_contra! hak
      nlinarith [hbound R hR, mul_pos (sub_pos.mpr hak) (sub_pos.mpr hWR)]
  exact hij (by exact_mod_cast (eqSlope i hi).trans (eqSlope j hj).symm)

end Counting
