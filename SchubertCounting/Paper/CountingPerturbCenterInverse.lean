module

public import SchubertCounting.Paper.CountingPerturbCenterOrder
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-! # The formal inverse of a formal map with invertible linear part

Since the linear part is invertible, solving in successive total degrees gives the formal
inverse. Let `F` be a list of power series in the variables `σ` over a commutative ring `R`,
without constant terms, whose linear part `A` (`linPart F`) has an inverse `A'`. Split
`F = A X + N` with `N` of order at least `2` (`nlPart F`). The degree recursion is the iteration
`G ↦ A'(X - N(G))` (`invStep`): by the contraction estimate `ordGe_subst_sub` each step fixes one
more total degree, and the coefficientwise limit `formalInv A' F` is a fixed point.

* `subst_formalInv`: `F(G) = X`, with `G = formalInv A' F`;
* `linPart_formalInv`: the linear part of `G` is `A'`;
* `formal_inverse`: **the formal inverse**: `G` is the unique list without constant terms with
  `F(G) = X`, and also `G(F) = X`.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- The linear part of a formal map: the matrix of its coefficients of degree one. -/
noncomputable def linPart (F : σ → MvPowerSeries σ R) : Matrix σ σ R :=
  fun i j => coeff (Finsupp.single j 1) (F i)

/-- The action of a constant matrix on a list of power series: `(A a)_i = ∑_j A_{ij} a_j`. -/
noncomputable def linApply {τ : Type*} (A : Matrix σ σ R) (a : σ → MvPowerSeries τ R) :
    σ → MvPowerSeries τ R := fun i => ∑ j, C (A i j) * a j

/-- The nonlinear part `N = F - A X` of a formal map with linear part `A`. -/
noncomputable def nlPart (F : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i => F i - linApply (linPart F) X i

section Lin

variable {τ : Type*}

/-- Applying `B` and then `A` to a list of series is applying `A B`. -/
theorem linApply_linApply (A B : Matrix σ σ R) (a : σ → MvPowerSeries τ R) :
    linApply A (linApply B a) = linApply (A * B) a := by
  funext i
  simp only [linApply, Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← mul_assoc]

/-- Applying the identity matrix leaves a list of series unchanged. -/
theorem linApply_one [DecidableEq σ] (a : σ → MvPowerSeries τ R) : linApply 1 a = a := by
  funext i
  simp [linApply, Matrix.one_apply]

/-- Applying a matrix commutes with differences. -/
theorem linApply_sub (A : Matrix σ σ R) (a b : σ → MvPowerSeries τ R) :
    linApply A a - linApply A b = linApply A (a - b) := by
  funext i
  simp [linApply, mul_sub, Finset.sum_sub_distrib]

/-- Applying a matrix preserves order at least `k`. -/
theorem OrdGe.linApply {k : ℕ} (A : Matrix σ σ R) {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, OrdGe k (a i)) (i : σ) : OrdGe k (Counting.linApply A a i) :=
  ordGe_sum _ fun j _ => by simpa using (ordGe_zero_left (C (A i j))).mul (ha j)

/-- Substituting `a` into the linear map `A X` gives `A a`. -/
theorem subst_linApply_X (A : Matrix σ σ R) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (i : σ) : (linApply A X i).subst a = linApply A a i := by
  rw [← coe_substAlgHom ha]
  simp only [linApply, map_sum, map_mul, coe_substAlgHom, subst_C, subst_X ha]

end Lin

variable [DecidableEq σ]

/-- The coefficients of the linear map `A X` are the entries of `A` in degree one. -/
theorem coeff_linApply_X (A : Matrix σ σ R) (i : σ) (μ : σ →₀ ℕ) :
    coeff μ (linApply A X i) = ∑ j, A i j * if μ = Finsupp.single j 1 then 1 else 0 := by
  simp only [linApply, map_sum, coeff_C_mul, coeff_X]

omit [Fintype σ] [DecidableEq σ] in
/-- Every variable has order at least one. -/
theorem ordGe_one_X (i : σ) : OrdGe 1 (X i : MvPowerSeries σ R) :=
  ordGe_one_iff.mpr (constantCoeff_X i)

omit [Fintype σ] in
/-- A finitely supported exponent of total degree below `2` is zero or a single variable. -/
theorem eq_zero_or_single_of_degree_lt_two {μ : σ →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
  refine ⟨j, ?_⟩
  have hj1 : 1 ≤ μ j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hsum : μ.degree = μ j + ∑ k ∈ μ.support.erase j, μ k := by
    rw [Finsupp.degree_apply, Finset.add_sum_erase _ _ hj]
  ext k
  by_cases hk : k = j
  · subst hk; rw [Finsupp.single_eq_same]; omega
  · have hs : (Finsupp.single j 1) k = 0 := by simp [Ne.symm hk]
    rw [hs]
    by_contra hne
    have hk' : k ∈ μ.support.erase j := Finset.mem_erase.mpr ⟨hk, Finsupp.mem_support_iff.mpr hne⟩
    have := Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) hk'
    omega

/-- The nonlinear part has no terms of degree below `2`. -/
theorem ordGe_two_nlPart {F : σ → MvPowerSeries σ R} (hF : ∀ i, constantCoeff (F i) = 0)
    (i : σ) : OrdGe 2 (nlPart F i) := by
  intro μ hμ
  rw [nlPart, map_sub, coeff_linApply_X]
  rcases eq_zero_or_single_of_degree_lt_two hμ with h0 | ⟨j, rfl⟩
  · subst h0
    rw [coeff_zero_eq_constantCoeff_apply, hF i]
    have h0 : ∀ j : σ, (0 : σ →₀ ℕ) ≠ Finsupp.single j 1 := fun j =>
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [h0]
  · rw [Finset.sum_eq_single j]
    · simp [linPart]
    · intro k _ hk
      have hk' : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h =>
        hk (Finsupp.single_left_injective one_ne_zero h).symm
      simp [hk']
    · simp

variable (A' : Matrix σ σ R) (F : σ → MvPowerSeries σ R)

/-- One step of the degree recursion: `G ↦ A'(X - N(G))`. -/
noncomputable def invStep (G : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  linApply A' fun i => X i - (nlPart F i).subst G

/-- The iterates of `invStep` from `0`. -/
noncomputable def invIter : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | t + 1 => invStep A' F (invIter t)

/-- The formal inverse: the coefficient of degree `d` is that of the `(d+1)`st iterate. -/
noncomputable def formalInv : σ → MvPowerSeries σ R :=
  fun i μ => coeff μ (invIter A' F (μ.degree + 1) i)

variable {A' F}

/-- One step of the degree recursion preserves order at least one. -/
theorem ordGe_one_invStep (hF : ∀ i, constantCoeff (F i) = 0) {G : σ → MvPowerSeries σ R}
    (hG : ∀ i, OrdGe 1 (G i)) (i : σ) : OrdGe 1 (invStep A' F G i) := by
  refine OrdGe.linApply A' (fun j => (ordGe_one_X j).sub ?_) i
  have hs : HasSubst G := hasSubst_of_constantCoeff_zero fun i => ordGe_one_iff.mp (hG i)
  refine ordGe_one_iff.mpr (constantCoeff_subst_eq_zero hs (fun i => ordGe_one_iff.mp (hG i)) ?_)
  exact ordGe_one_iff.mp ((ordGe_two_nlPart hF j).mono (by norm_num))

/-- One step improves agreement by one degree. -/
theorem ordGe_invStep_sub (hF : ∀ i, constantCoeff (F i) = 0) {k : ℕ}
    {G G' : σ → MvPowerSeries σ R} (hG : ∀ i, OrdGe 1 (G i)) (hG' : ∀ i, OrdGe 1 (G' i))
    (hd : ∀ i, OrdGe k (G i - G' i)) (i : σ) :
    OrdGe (k + 1) (invStep A' F G i - invStep A' F G' i) := by
  rw [invStep, invStep, ← Pi.sub_apply, linApply_sub]
  refine OrdGe.linApply A' (fun j => ?_) i
  have e : (X j - (nlPart F j).subst G) - (X j - (nlPart F j).subst G') =
      -((nlPart F j).subst G - (nlPart F j).subst G') := by ring
  simp only [Pi.sub_apply]
  rw [e]
  exact (ordGe_subst_sub hG hG' hd (ordGe_two_nlPart hF j)).neg

/-- Every iterate of the degree recursion has order at least one. -/
theorem ordGe_one_invIter (hF : ∀ i, constantCoeff (F i) = 0) :
    ∀ t i, OrdGe 1 (invIter A' F t i)
  | 0, i => by simpa [invIter] using ordGe_zero 1
  | t + 1, i => ordGe_one_invStep hF (ordGe_one_invIter hF t) i

/-- Consecutive iterates of the degree recursion agree below degree `t + 1`. -/
theorem ordGe_invIter_succ_sub (hF : ∀ i, constantCoeff (F i) = 0) :
    ∀ t i, OrdGe (t + 1) (invIter A' F (t + 1) i - invIter A' F t i)
  | 0, i => by
    simpa [invIter] using ordGe_one_invStep hF (G := 0) (fun _ => ordGe_zero 1) i
  | t + 1, i => ordGe_invStep_sub hF (ordGe_one_invIter hF _) (ordGe_one_invIter hF _)
      (ordGe_invIter_succ_sub hF t) i

/-- The iterates `s ≤ t` of the degree recursion agree below degree `s + 1`. -/
theorem ordGe_invIter_sub (hF : ∀ i, constantCoeff (F i) = 0) {s t : ℕ} (h : s ≤ t)
    (i : σ) : OrdGe (s + 1) (invIter A' F t i - invIter A' F s i) := by
  induction t, h using Nat.le_induction with
  | base => simpa using ordGe_zero (s + 1)
  | succ t hst ih =>
    have e : invIter A' F (t + 1) i - invIter A' F s i =
        (invIter A' F (t + 1) i - invIter A' F t i) + (invIter A' F t i - invIter A' F s i) := by
      ring
    rw [e]
    exact ((ordGe_invIter_succ_sub hF t i).mono (by omega)).add ih

/-- Below degree `t` the coefficients of the formal inverse are those of the `t`-th iterate. -/
theorem coeff_formalInv (hF : ∀ i, constantCoeff (F i) = 0) {t : ℕ} {μ : σ →₀ ℕ}
    (hμ : μ.degree < t) (i : σ) :
    coeff μ (formalInv A' F i) = coeff μ (invIter A' F t i) := by
  rw [coeff_apply (formalInv A' F i)]
  have h := ordGe_invIter_sub (A' := A') hF (show μ.degree + 1 ≤ t by omega) i μ (by omega)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- The formal inverse agrees with the `t`-th iterate below degree `t`. -/
theorem ordGe_formalInv_sub (hF : ∀ i, constantCoeff (F i) = 0) (t : ℕ) (i : σ) :
    OrdGe t (formalInv A' F i - invIter A' F t i) := fun μ hμ => by
  rw [map_sub, coeff_formalInv hF hμ, sub_self]

/-- The formal inverse has no constant terms. -/
theorem ordGe_one_formalInv (hF : ∀ i, constantCoeff (F i) = 0) (i : σ) :
    OrdGe 1 (formalInv A' F i) := by
  have := (ordGe_formalInv_sub (A' := A') hF 1 i).add (ordGe_one_invIter (A' := A') hF 1 i)
  rwa [sub_add_cancel] at this

/-- The limit is a fixed point of the degree recursion. -/
theorem invStep_formalInv (hF : ∀ i, constantCoeff (F i) = 0) :
    invStep A' F (formalInv A' F) = formalInv A' F := by
  funext i
  ext μ
  rw [← sub_eq_zero, ← map_sub]
  set t := μ.degree
  have h1 := ordGe_invStep_sub (A' := A') hF (ordGe_one_formalInv (A' := A') hF)
    (ordGe_one_invIter (A' := A') hF t) (ordGe_formalInv_sub (A' := A') hF t) i
  have h2 := ordGe_formalInv_sub (A' := A') hF (t + 1) i
  have e : invStep A' F (formalInv A' F) i - formalInv A' F i =
      (invStep A' F (formalInv A' F) i - invStep A' F (invIter A' F t) i) -
        (formalInv A' F i - invIter A' F (t + 1) i) := by
    simp only [invIter]; ring
  rw [e]
  exact (h1.sub h2) μ (by omega)

variable (hF : ∀ i, constantCoeff (F i) = 0) (hA : linPart F * A' = 1)
include hF hA

omit hA in
/-- The formal inverse can be substituted into power series. -/
theorem hasSubst_formalInv : HasSubst (formalInv A' F) :=
  hasSubst_of_constantCoeff_zero fun i => ordGe_one_iff.mp (ordGe_one_formalInv hF i)

/-- `F(G) = X` for the formal inverse `G`. -/
theorem subst_formalInv (i : σ) : (F i).subst (formalInv A' F) = X i := by
  have hs := hasSubst_formalInv (A' := A') hF
  have hfix := invStep_formalInv (A' := A') hF
  have hlin : linApply (linPart F) (formalInv A' F) =
      fun i => X i - (nlPart F i).subst (formalInv A' F) := by
    conv_lhs => rw [← hfix, invStep, linApply_linApply, hA, linApply_one]
  have e : F i = linApply (linPart F) X i + nlPart F i := by rw [nlPart, add_sub_cancel]
  rw [e, subst_add hs, subst_linApply_X _ hs, hlin, sub_add_cancel]

omit hA in
/-- The nonlinear part of `F`, evaluated at the formal inverse, has order at least `2`. -/
theorem ordGe_two_subst_nlPart (i : σ) : OrdGe 2 ((nlPart F i).subst (formalInv A' F)) := by
  have h := ordGe_subst_sub (k := 1) (a' := 0) (ordGe_one_formalInv (A' := A') hF)
    (fun _ => ordGe_zero 1) (fun j => by simpa using ordGe_one_formalInv (A' := A') hF j)
    (ordGe_two_nlPart hF i)
  have h0 : (nlPart F i).subst (0 : σ → MvPowerSeries σ R) = 0 :=
    subst_zero_of_constantCoeff_zero
      (ordGe_one_iff.mp ((ordGe_two_nlPart hF i).mono (by norm_num)))
  rwa [h0, sub_zero] at h

omit hA in
/-- The linear part of the formal inverse is `A'`. -/
theorem linPart_formalInv : linPart (formalInv A' F) = A' := by
  ext i j
  rw [linPart, ← invStep_formalInv hF, invStep, linApply, map_sum]
  have hz : ∀ k, coeff (Finsupp.single j 1) ((nlPart F k).subst (formalInv A' F)) = 0 :=
    fun k => ordGe_two_subst_nlPart hF k _ (by simp)
  rw [Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X, hz]
  · intro k _ hk
    have hk' : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h =>
      hk (Finsupp.single_left_injective one_ne_zero h).symm
    simp [coeff_C_mul, coeff_X, hz, hk']
  · simp

end Counting
