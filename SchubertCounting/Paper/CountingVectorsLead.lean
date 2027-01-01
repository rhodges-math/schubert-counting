module

public import SchubertCounting.Paper.CountingLabelValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Lowest terms of polynomials in the shear parameters

The monomial `q^α` has value `α · W ∈ ℚ^N`, in the lexicographic order of §2.6 (`expVal`). For a
polynomial `f ∈ ℂ[q]`:
* `ValGe W f V`, `ValGt W f V`: every monomial of `f` has value at least, resp. greater than, `V`;
* `IsLowest W f α`: `α` is the unique monomial of least value of `f`.

These are stable under sums and products, and a determinant whose expansion has one term with a
unique lowest monomial and all other terms strictly above it has that lowest monomial
(`isLowest_det`). With independent values every nonzero polynomial has a unique lowest monomial
(`isLowest_lowExp`). These are the computations with lowest terms for the face of a consistent
label.
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {d b : ℕ} (W : Fin d → Fin b → ℚ)

/-- Every monomial of `f` has value at least `V`. -/
def ValGe (f : MvPolynomial (Fin d) ℂ) (V : Fin b → ℚ) : Prop :=
  ∀ α ∈ f.support, toLex V ≤ toLex (expVal W α)

/-- Every monomial of `f` has value greater than `V`. -/
def ValGt (f : MvPolynomial (Fin d) ℂ) (V : Fin b → ℚ) : Prop :=
  ∀ α ∈ f.support, toLex V < toLex (expVal W α)

/-- `α` is the unique monomial of least value of `f`. -/
def IsLowest (f : MvPolynomial (Fin d) ℂ) (α : Fin d →₀ ℕ) : Prop :=
  α ∈ f.support ∧ ∀ β ∈ f.support, β ≠ α → toLex (expVal W α) < toLex (expVal W β)

variable {W} {f g : MvPolynomial (Fin d) ℂ} {V V' : Fin b → ℚ} {α β : Fin d →₀ ℕ}

/-- The value of a product of monomials is the sum of their values. -/
theorem expVal_add (α β : Fin d →₀ ℕ) : expVal W (α + β) = expVal W α + expVal W β := by
  simp only [expVal, add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]

/-- The constant monomial has value zero. -/
theorem expVal_zero : expVal W (0 : Fin d →₀ ℕ) = 0 := by simp [expVal]

/-- The support of `1` is the constant monomial. -/
theorem eq_zero_of_mem_support_one (h : α ∈ (1 : MvPolynomial (Fin d) ℂ).support) : α = 0 := by
  by_contra hne
  exact (mem_support_iff.1 h) (by rw [coeff_one, ite_eq_right_iff.2 fun h => absurd h hne])

/-- Every monomial of `f` has value at least the value `ν f` of `f`. -/
theorem valGe_polyVec (f : MvPolynomial (Fin d) ℂ) : ValGe W f (polyVec W f) :=
  fun _ hα => polyVec_le W hα

/-- A strict bound is a bound. -/
theorem ValGt.valGe (h : ValGt W f V) : ValGe W f V := fun α hα => (h α hα).le

/-- Bounds on the monomials of a sum. -/
theorem ValGe.add (hf : ValGe W f V) (hg : ValGe W g V) : ValGe W (f + g) V := by
  classical
  intro α hα
  rcases Finset.mem_union.1 (support_add hα) with h | h
  exacts [hf α h, hg α h]

/-- Strict bounds on the monomials of a sum. -/
theorem ValGt.add (hf : ValGt W f V) (hg : ValGt W g V) : ValGt W (f + g) V := by
  classical
  intro α hα
  rcases Finset.mem_union.1 (support_add hα) with h | h
  exacts [hf α h, hg α h]

/-- Bounds on the monomials of a finite sum. -/
theorem valGe_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin d) ℂ)
    (h : ∀ i ∈ s, ValGe W (F i) V) : ValGe W (∑ i ∈ s, F i) V := by
  classical
  intro α hα
  obtain ⟨i, hi, hα'⟩ := Finset.mem_biUnion.1 (support_sum hα)
  exact h i hi α hα'

/-- Strict bounds on the monomials of a finite sum. -/
theorem valGt_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin d) ℂ)
    (h : ∀ i ∈ s, ValGt W (F i) V) : ValGt W (∑ i ∈ s, F i) V := by
  classical
  intro α hα
  obtain ⟨i, hi, hα'⟩ := Finset.mem_biUnion.1 (support_sum hα)
  exact h i hi α hα'

/-- Multiplying by a unit integer keeps the bounds. -/
theorem ValGe.units_smul (h : ValGe W f V) (u : ℤˣ) : ValGe W (u • f) V :=
  fun α hα => h α (support_smul hα)

/-- Multiplying by a unit integer keeps the strict bounds. -/
theorem ValGt.units_smul (h : ValGt W f V) (u : ℤˣ) : ValGt W (u • f) V :=
  fun α hα => h α (support_smul hα)

/-- Bounds on the monomials of a product. -/
theorem ValGe.mul (hf : ValGe W f V) (hg : ValGe W g V') : ValGe W (f * g) (V + V') := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul f g hα)
  rw [expVal_add]
  exact add_le_add (hf β hβ) (hg γ hγ)

/-- A strict bound on one factor gives a strict bound on a product. -/
theorem ValGt.mul_valGe (hf : ValGt W f V) (hg : ValGe W g V') : ValGt W (f * g) (V + V') := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul f g hα)
  rw [expVal_add]
  exact add_lt_add_of_lt_of_le (hf β hβ) (hg γ hγ)

/-- Bounds on the monomials of a finite product. -/
theorem valGe_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → MvPolynomial (Fin d) ℂ)
    (U : ι → Fin b → ℚ) (h : ∀ i ∈ s, ValGe W (F i) (U i)) :
    ValGe W (∏ i ∈ s, F i) (∑ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro α hα
    rw [Finset.prod_empty] at hα
    rw [eq_zero_of_mem_support_one hα, expVal_zero, Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A strict bound on one factor gives a strict bound on a finite product. -/
theorem valGt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → MvPolynomial (Fin d) ℂ)
    (U : ι → Fin b → ℚ) {i₀ : ι} (hi₀ : i₀ ∈ s) (h₀ : ValGt W (F i₀) (U i₀))
    (h : ∀ i ∈ s, ValGe W (F i) (U i)) : ValGt W (∏ i ∈ s, F i) (∑ i ∈ s, U i) := by
  rw [← Finset.mul_prod_erase s F hi₀, ← Finset.add_sum_erase s U hi₀]
  exact h₀.mul_valGe (valGe_prod _ _ _ fun i hi => h i (Finset.mem_of_mem_erase hi))

/-- A polynomial with a lowest monomial is nonzero. -/
theorem IsLowest.ne_zero (h : IsLowest W f α) : f ≠ 0 := by
  rintro rfl
  have := h.1
  simp at this

/-- The lowest monomial bounds all monomials. -/
theorem IsLowest.valGe (h : IsLowest W f α) : ValGe W f (expVal W α) := fun β hβ => by
  by_cases e : β = α
  · rw [e]
  · exact (h.2 β hβ e).le

/-- The lowest monomial is unique. -/
theorem IsLowest.unique (h : IsLowest W f α) (h' : IsLowest W f β) : α = β := by
  by_contra hne
  exact lt_asymm (h.2 β h'.1 (Ne.symm hne)) (h'.2 α h.1 hne)

/-- With independent values, the exponent of least value is the unique lowest monomial. -/
theorem isLowest_lowExp (hW : LinearIndependent ℚ W) (hf : f ≠ 0) :
    IsLowest W f (lowExp W f) :=
  ⟨lowExp_mem W hf, fun β hβ hne => by
    rw [expVal_lowExp W hf]
    exact polyVec_lt_expVal hW hβ hne⟩

/-- **Lowest terms multiply**: the lowest monomial of a product is the product of the lowest
monomials, with the product of their coefficients. -/
theorem IsLowest.mul (hf : IsLowest W f α) (hg : IsLowest W g β) :
    IsLowest W (f * g) (α + β) ∧ (f * g).coeff (α + β) = f.coeff α * g.coeff β := by
  classical
  have hc : (f * g).coeff (α + β) = f.coeff α * g.coeff β := by
    rw [coeff_mul, Finset.sum_eq_single (α, β)]
    · rintro ⟨x, y⟩ hxy hne
      rw [Finset.mem_antidiagonal] at hxy
      dsimp only at hxy
      by_cases hx : x ∈ f.support
      · by_cases hy : y ∈ g.support
        · exfalso
          have hxα : x ≠ α := by
            intro h
            apply hne
            subst h
            rw [add_left_cancel hxy]
          have h1 := add_lt_add_of_lt_of_le (hf.2 x hx hxα) (hg.valGe y hy)
          have h2 : expVal W x + expVal W y = expVal W α + expVal W β := by
            rw [← expVal_add, ← expVal_add, hxy]
          exact h1.ne (congrArg toLex h2.symm)
        · rw [notMem_support_iff.1 hy, mul_zero]
      · rw [notMem_support_iff.1 hx, zero_mul]
    · intro h
      exact absurd (by simp : (α, β) ∈ Finset.antidiagonal (α + β)) h
  refine ⟨⟨mem_support_iff.2 (by
    rw [hc]
    exact mul_ne_zero (mem_support_iff.1 hf.1) (mem_support_iff.1 hg.1)), fun γ hγ hne => ?_⟩, hc⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul f g hγ)
  rw [expVal_add, expVal_add]
  by_cases hxα : x = α
  · subst hxα
    have hyβ : y ≠ β := fun h => hne (by rw [h])
    exact add_lt_add_of_le_of_lt le_rfl (hg.2 y hy hyβ)
  · exact add_lt_add_of_lt_of_le (hf.2 x hx hxα) (hg.valGe y hy)

/-- `1` has the lowest monomial `q^0`. -/
theorem isLowest_one : IsLowest W (1 : MvPolynomial (Fin d) ℂ) 0 :=
  ⟨mem_support_iff.2 (by
    rw [coeff_one, ite_eq_left_iff.2 fun h => absurd rfl h]; exact one_ne_zero),
    fun β hβ hne => absurd (eq_zero_of_mem_support_one hβ) hne⟩

/-- Lowest terms of a finite product. -/
theorem isLowest_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → MvPolynomial (Fin d) ℂ)
    (A : ι → Fin d →₀ ℕ) (h : ∀ i ∈ s, IsLowest W (F i) (A i)) :
    IsLowest W (∏ i ∈ s, F i) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isLowest_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

/-- Lowest terms of a power. -/
theorem IsLowest.pow (h : IsLowest W f α) (m : ℕ) : IsLowest W (f ^ m) (m • α) := by
  induction m with
  | zero => simpa using isLowest_one
  | succ m ih => rw [pow_succ, succ_nsmul]; exact (ih.mul h).1

/-- Multiplying by a unit integer keeps the lowest monomial. -/
theorem IsLowest.units_smul (h : IsLowest W f α) (u : ℤˣ) : IsLowest W (u • f) α := by
  rcases Int.units_eq_one_or u with hu | hu
  · rw [hu, one_smul]; exact h
  · rw [hu, Units.neg_smul, one_smul]
    refine ⟨?_, fun β hβ hne => h.2 β ?_ hne⟩
    · rw [support_neg]; exact h.1
    · rwa [support_neg] at hβ

/-- Adding monomials strictly above the lowest monomial keeps it. -/
theorem IsLowest.add_valGt (hf : IsLowest W f α) (hg : ValGt W g (expVal W α)) :
    IsLowest W (f + g) α := by
  classical
  have hg0 : g.coeff α = 0 := notMem_support_iff.1 fun h => lt_irrefl _ (hg α h)
  refine ⟨mem_support_iff.2 (by simpa [hg0] using mem_support_iff.1 hf.1),
    fun β hβ hne => ?_⟩
  rcases Finset.mem_union.1 (support_add hβ) with h | h
  exacts [hf.2 β h hne, hg β h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bounds on the monomials of a determinant from bounds on the terms of its expansion. -/
theorem valGe_det (A : Matrix ι ι (MvPolynomial (Fin d) ℂ))
    (h : ∀ σ : Equiv.Perm ι, ValGe W (∏ i, A (σ i) i) V) : ValGe W A.det V := by
  rw [Matrix.det_apply]
  exact valGe_sum _ _ fun σ _ => (h σ).units_smul _

/-- Strict bounds on the monomials of a determinant. -/
theorem valGt_det (A : Matrix ι ι (MvPolynomial (Fin d) ℂ))
    (h : ∀ σ : Equiv.Perm ι, ValGt W (∏ i, A (σ i) i) V) : ValGt W A.det V := by
  rw [Matrix.det_apply]
  exact valGt_sum _ _ fun σ _ => (h σ).units_smul _

/-- **The lowest term of a determinant**: if one term of the expansion has a unique lowest
monomial and all other terms lie strictly above it, it is the lowest monomial of the
determinant. -/
theorem isLowest_det (A : Matrix ι ι (MvPolynomial (Fin d) ℂ)) (σ₀ : Equiv.Perm ι)
    {κ : Fin d →₀ ℕ} (h₀ : IsLowest W (∏ i, A (σ₀ i) i) κ)
    (h : ∀ σ, σ ≠ σ₀ → ValGt W (∏ i, A (σ i) i) (expVal W κ)) : IsLowest W A.det κ := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀)]
  exact (h₀.units_smul _).add_valGt
    (valGt_sum _ _ fun σ hσ => (h σ (Finset.ne_of_mem_erase hσ)).units_smul _)

end Counting
