module

public import SchubertCounting.SeriesFields.Taylor
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.MoveAdd

/-!
# Lifting solutions of square systems over a power series ring

Let `F` be a square system of polynomials over `R⟦X⟧`. A zero `x₀` of its reduction modulo `X`
at which the Jacobian is invertible lifts uniquely to a zero over `R⟦X⟧` with constant terms
`x₀`. This is the first step of the lifting of solutions over Puiseux fields: at each successive
degree the same Jacobian determines the next coefficients. We realize the degree recursion as the
simplified Newton iteration `x ↦ x - J₀⁻¹ F(x)`, which gains one degree at each step.
-/

@[expose] public section

namespace SeriesFields

open MvPolynomial Matrix

variable {A B : Type*} [CommRing A] [CommRing B] {σ : Type*}

/-- Evaluation commutes with a ring homomorphism applied to coefficients and values. -/
theorem hom_eval_eq (φ : A →+* B) (x : σ → A) (P : MvPolynomial σ A) :
    φ (eval x P) = eval (φ ∘ x) (map φ P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

variable {R : Type*} [CommRing R]

/-- The reduction modulo `X` of a system over `R⟦X⟧`. -/
noncomputable def residueSystem (F : σ → MvPolynomial σ (PowerSeries R)) :
    σ → MvPolynomial σ R :=
  fun i => map PowerSeries.constantCoeff (F i)

private theorem dvd_of_constantCoeff_eq (f g : PowerSeries R)
    (h : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) :
    PowerSeries.X ∣ f - g := by
  rw [PowerSeries.X_dvd_iff, map_sub, h, sub_self]

private theorem eq_zero_of_forall_dvd (f : PowerSeries R)
    (h : ∀ n, PowerSeries.X ^ (n + 1) ∣ f) : f = 0 := by
  ext n
  exact (PowerSeries.X_pow_dvd_iff.1 (h n)) n (Nat.lt_succ_self n)

private theorem mem_span_iff (n : ℕ) (f : PowerSeries R) :
    f ∈ Ideal.span {(PowerSeries.X : PowerSeries R) ^ n} ↔ PowerSeries.X ^ n ∣ f :=
  Ideal.mem_span_singleton

private theorem dvd_of_mem_sq (n : ℕ) (f : PowerSeries R)
    (h : f ∈ Ideal.span {(PowerSeries.X : PowerSeries R) ^ (n + 1)} ^ 2) :
    PowerSeries.X ^ (n + 2) ∣ f := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at h
  exact (pow_dvd_pow _ (by omega)).trans h

/-- Near a point with constant terms `x₀`, the Jacobian over `R⟦X⟧` agrees modulo `X` with the
residue Jacobian. -/
private theorem jacobian_sub_dvd (F : σ → MvPolynomial σ (PowerSeries R)) (x₀ : σ → R)
    (y : σ → PowerSeries R) (hy : ∀ i, PowerSeries.constantCoeff (y i) = x₀ i) (i j : σ) :
    PowerSeries.X ∣ jacobianAt F y i j -
      PowerSeries.C (jacobianAt (residueSystem F) x₀ i j) := by
  apply dvd_of_constantCoeff_eq
  rw [jacobianAt_apply, jacobianAt_apply, PowerSeries.constantCoeff_C, hom_eval_eq,
    residueSystem, pderiv_map, show (PowerSeries.constantCoeff ∘ y) = x₀ from funext hy]

variable [Fintype σ] [DecidableEq σ]

/-- One step of the simplified Newton iteration gains one degree. -/
private theorem newton_step (F : σ → MvPolynomial σ (PowerSeries R)) (x₀ : σ → R)
    (Binv : Matrix σ σ R) (hB : jacobianAt (residueSystem F) x₀ * Binv = 1) (n : ℕ)
    (y : σ → PowerSeries R) (hy : ∀ i, PowerSeries.constantCoeff (y i) = x₀ i)
    (hF : ∀ i, PowerSeries.X ^ (n + 1) ∣ eval y (F i)) :
    let h := -((Binv.map PowerSeries.C) *ᵥ fun i => eval y (F i))
    (∀ i, PowerSeries.X ^ (n + 1) ∣ h i) ∧ ∀ i, PowerSeries.X ^ (n + 2) ∣ eval (y + h) (F i) := by
  intro h
  have hh : ∀ i, PowerSeries.X ^ (n + 1) ∣ h i := by
    intro i
    simp only [h, Pi.neg_apply, Matrix.mulVec, dvd_neg, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hF j) _
  refine ⟨hh, fun i => ?_⟩
  let I := Ideal.span {(PowerSeries.X : PowerSeries R) ^ (n + 1)}
  have hT := eval_add_sub_sub_mem I (F i) y h fun j => (mem_span_iff _ _).2 (hh j)
  have hT' := dvd_of_mem_sq n _ hT
  -- the Jacobian at `y` is the residue Jacobian plus a multiple of `X`
  have hJ : ∀ j, ∃ e, jacobianAt F y i j =
      PowerSeries.C (jacobianAt (residueSystem F) x₀ i j) + PowerSeries.X * e := by
    intro j
    obtain ⟨e, he⟩ := jacobian_sub_dvd F x₀ y hy i j
    exact ⟨e, by rw [← he]; ring⟩
  choose e he using hJ
  have hlin : ∑ j, eval y (pderiv j (F i)) * h j =
      -eval y (F i) + PowerSeries.X * ∑ j, e j * h j := by
    have h1 : ∑ j, PowerSeries.C (jacobianAt (residueSystem F) x₀ i j) * h j =
        -eval y (F i) := by
      have := congrFun (congrArg (fun M => M *ᵥ fun i => eval y (F i))
        (congrArg (Matrix.map · PowerSeries.C) hB)) i
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
        ← Matrix.mulVec_mulVec, Matrix.one_mulVec] at this
      simp only [h, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [← this]; rfl
    simp only [← jacobianAt_apply, he, add_mul, Finset.sum_add_distrib, h1, Finset.mul_sum,
      mul_assoc]
  have hX : PowerSeries.X ^ (n + 2) ∣ PowerSeries.X * ∑ j, e j * h j := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hh j) _)
  have : eval (y + h) (F i) = (eval (y + h) (F i) - eval y (F i) -
      ∑ j, eval y (pderiv j (F i)) * h j) + PowerSeries.X * ∑ j, e j * h j := by
    rw [hlin]; ring
  rw [this]; exact dvd_add hT' hX

/-- The simplified Newton iteration `y ↦ y - J₀⁻¹ F(y)` started at the constant point `x₀`. -/
private noncomputable def newtonSeq (F : σ → MvPolynomial σ (PowerSeries R)) (x₀ : σ → R)
    (Binv : Matrix σ σ R) : ℕ → σ → PowerSeries R
  | 0 => fun i => PowerSeries.C (x₀ i)
  | n + 1 => newtonSeq F x₀ Binv n +
      -((Binv.map PowerSeries.C) *ᵥ fun i => eval (newtonSeq F x₀ Binv n) (F i))

section Iteration

variable (F : σ → MvPolynomial σ (PowerSeries R)) (x₀ : σ → R) (Binv : Matrix σ σ R)
  (h0 : ∀ i, eval x₀ (residueSystem F i) = 0)
  (hB : jacobianAt (residueSystem F) x₀ * Binv = 1)
include h0 hB

private theorem newtonSeq_spec (n : ℕ) :
    (∀ i, PowerSeries.constantCoeff (newtonSeq F x₀ Binv n i) = x₀ i) ∧
      ∀ i, PowerSeries.X ^ (n + 1) ∣ eval (newtonSeq F x₀ Binv n) (F i) := by
  induction n with
  | zero =>
    refine ⟨fun i => by simp [newtonSeq], fun i => ?_⟩
    rw [zero_add, pow_one, PowerSeries.X_dvd_iff, hom_eval_eq]
    convert h0 i
    · funext j; simp [newtonSeq]
    · rfl
  | succ n ih =>
    obtain ⟨hh, hF⟩ := newton_step F x₀ Binv hB n _ ih.1 ih.2
    refine ⟨fun i => ?_, hF⟩
    have hX : PowerSeries.X ∣ (-((Binv.map PowerSeries.C) *ᵥ
        fun i => eval (newtonSeq F x₀ Binv n) (F i))) i :=
      (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (hh i)
    rw [PowerSeries.X_dvd_iff] at hX
    simp only [newtonSeq, Pi.add_apply, map_add, hX, add_zero, ih.1 i]

private theorem newtonSeq_succ_sub (n : ℕ) (i : σ) :
    PowerSeries.X ^ (n + 1) ∣ newtonSeq F x₀ Binv (n + 1) i - newtonSeq F x₀ Binv n i := by
  have := (newton_step F x₀ Binv hB n _ (newtonSeq_spec F x₀ Binv h0 hB n).1
    (newtonSeq_spec F x₀ Binv h0 hB n).2).1 i
  simpa [newtonSeq] using this

private theorem newtonSeq_sub (k n : ℕ) (hkn : k ≤ n) (i : σ) :
    PowerSeries.X ^ (k + 1) ∣ newtonSeq F x₀ Binv n i - newtonSeq F x₀ Binv k i := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have e : newtonSeq F x₀ Binv (n + 1) i - newtonSeq F x₀ Binv k i =
        (newtonSeq F x₀ Binv (n + 1) i - newtonSeq F x₀ Binv n i) +
        (newtonSeq F x₀ Binv n i - newtonSeq F x₀ Binv k i) := by ring
    rw [e]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans
      (newtonSeq_succ_sub F x₀ Binv h0 hB n i)) ih

/-- The limit of the Newton iteration, read off coefficientwise. -/
private noncomputable def newtonLimit : σ → PowerSeries R :=
  fun i => PowerSeries.mk fun k => PowerSeries.coeff k (newtonSeq F x₀ Binv k i)

private theorem newtonLimit_sub (n : ℕ) (i : σ) :
    PowerSeries.X ^ (n + 1) ∣ newtonLimit F x₀ Binv i - newtonSeq F x₀ Binv n i := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  have := PowerSeries.X_pow_dvd_iff.1 (newtonSeq_sub F x₀ Binv h0 hB m n (by omega) i) m
    (Nat.lt_succ_self m)
  simp only [newtonLimit, map_sub, PowerSeries.coeff_mk] at this ⊢
  rw [sub_eq_zero] at this ⊢
  exact this.symm

private theorem newtonLimit_spec :
    (∀ i, PowerSeries.constantCoeff (newtonLimit F x₀ Binv i) = x₀ i) ∧
      ∀ i, eval (newtonLimit F x₀ Binv) (F i) = 0 := by
  refine ⟨fun i => ?_, fun i => eq_zero_of_forall_dvd _ fun n => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [newtonLimit, newtonSeq]
  · let I := Ideal.span {(PowerSeries.X : PowerSeries R) ^ (n + 1)}
    have hm := eval_add_sub_mem I (F i) (newtonSeq F x₀ Binv n)
      (newtonLimit F x₀ Binv - newtonSeq F x₀ Binv n)
      fun j => Ideal.mem_span_singleton.2 (newtonLimit_sub F x₀ Binv h0 hB n j)
    rw [add_sub_cancel, Ideal.mem_span_singleton] at hm
    have := dvd_add hm ((newtonSeq_spec F x₀ Binv h0 hB n).2 i)
    rwa [sub_add_cancel] at this

end Iteration

/-- Two zeros over `R⟦X⟧` with the same constant terms, at which the residue Jacobian has a
left inverse, agree to every order. -/
private theorem zero_unique (F : σ → MvPolynomial σ (PowerSeries R)) (x₀ : σ → R)
    (Binv : Matrix σ σ R) (hB : Binv * jacobianAt (residueSystem F) x₀ = 1)
    (x x' : σ → PowerSeries R) (hx : ∀ i, PowerSeries.constantCoeff (x i) = x₀ i)
    (hx' : ∀ i, PowerSeries.constantCoeff (x' i) = x₀ i)
    (hF : ∀ i, eval x (F i) = 0) (hF' : ∀ i, eval x' (F i) = 0) : x = x' := by
  have key : ∀ n i, PowerSeries.X ^ (n + 1) ∣ x' i - x i := by
    intro n
    induction n with
    | zero => intro i; rw [zero_add, pow_one]; exact dvd_of_constantCoeff_eq _ _ (by rw [hx, hx'])
    | succ n ih =>
      let d := x' - x
      let I := Ideal.span {(PowerSeries.X : PowerSeries R) ^ (n + 1)}
      have hJd : ∀ i, PowerSeries.X ^ (n + 2) ∣
          ((jacobianAt (residueSystem F) x₀).map PowerSeries.C *ᵥ d) i := by
        intro i
        have hT := dvd_of_mem_sq n _ (eval_add_sub_sub_mem I (F i) x d
          fun j => Ideal.mem_span_singleton.2 (ih j))
        rw [add_sub_cancel, hF i, hF' i, sub_zero, zero_sub, dvd_neg] at hT
        have hJ : ∀ j, ∃ e, jacobianAt F x i j =
            PowerSeries.C (jacobianAt (residueSystem F) x₀ i j) + PowerSeries.X * e := by
          intro j
          obtain ⟨e, he⟩ := jacobian_sub_dvd F x₀ x hx i j
          exact ⟨e, by rw [← he]; ring⟩
        choose e he using hJ
        simp only [← jacobianAt_apply, he, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum] at hT
        have hX : PowerSeries.X ^ (n + 2) ∣ PowerSeries.X * ∑ j, e j * d j := by
          rw [pow_succ']
          exact mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (ih j) _)
        have := (dvd_add_left hX).1 hT
        simpa [Matrix.mulVec, dotProduct] using this
      intro i
      have e : d = (Binv.map PowerSeries.C) *ᵥ
          ((jacobianAt (residueSystem F) x₀).map PowerSeries.C *ᵥ d) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hB,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      have : x' i - x i = d i := rfl
      rw [this, e]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hJd j) _
  funext i
  have := eq_zero_of_forall_dvd _ fun n => key n i
  exact (sub_eq_zero.1 this).symm

/-- **Lifting over `R⟦X⟧`.** A zero `x₀` over `R` of the reduction of a square polynomial system
over `R⟦X⟧`, at which the Jacobian is invertible, lifts uniquely to a zero over `R⟦X⟧` with
constant terms `x₀`. -/
theorem existsUnique_powerSeries_zero (F : σ → MvPolynomial σ (PowerSeries R)) (x₀ : σ → R)
    (h0 : ∀ i, eval x₀ (residueSystem F i) = 0)
    (hJ : IsUnit (jacobianAt (residueSystem F) x₀).det) :
    ∃! x : σ → PowerSeries R,
      (∀ i, PowerSeries.constantCoeff (x i) = x₀ i) ∧ ∀ i, eval x (F i) = 0 := by
  let J := jacobianAt (residueSystem F) x₀
  refine ⟨newtonLimit F x₀ J⁻¹, newtonLimit_spec F x₀ J⁻¹ h0 (Matrix.mul_nonsing_inv J hJ),
    fun x' hx' => ?_⟩
  have hs := newtonLimit_spec F x₀ J⁻¹ h0 (Matrix.mul_nonsing_inv J hJ)
  exact zero_unique F x₀ J⁻¹ (Matrix.nonsing_inv_mul J hJ) _ _ hs.1 hx'.1 hs.2 hx'.2 |>.symm

end SeriesFields
