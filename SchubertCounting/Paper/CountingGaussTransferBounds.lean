module

public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
# Valuation bounds for the anchor solve

The restricted graph times the inverse of the support square gives the
inverse of the anchor square. Bounds on matrix entries pass through this
product. They bound the scalar anchor determinant above and exclude the
disappearance of an invertible square under endpoint specialization.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {K Γ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Entrywise lower bounds add under matrix multiplication. -/
theorem val_matrix_mul_lower {i j k : Type*} [Fintype j] (ν : AddValuation K (WithTop Γ))
    (A : Matrix i j K) (B : Matrix j k K) {a b : WithTop Γ}
    (hA : ∀ e f, a ≤ ν (A e f)) (hB : ∀ e f, b ≤ ν (B e f)) (e : i) (f : k) :
    a + b ≤ ν ((A * B) e f) := by
  rw [Matrix.mul_apply]
  exact ν.map_le_sum fun j _ => by rw [ν.map_mul]; exact add_le_add (hA e j) (hB j f)

/-- Entrywise lower bounds add when a matrix acts on a column. -/
theorem val_mulVec_lower {i j : Type*} [Fintype j] (ν : AddValuation K (WithTop Γ))
    (A : Matrix i j K) (x : j → K) {a b : WithTop Γ}
    (hA : ∀ e f, a ≤ ν (A e f)) (hx : ∀ f, b ≤ ν (x f)) (e : i) :
    a + b ≤ ν ((A *ᵥ x) e) := by
  change a + b ≤ ν (∑ f, A e f * x f)
  exact ν.map_le_sum fun f _ => by rw [ν.map_mul]; exact add_le_add (hA e f) (hx f)

/-- Entrywise bounds on the inverse support square and the restricted graph give
entrywise bounds on the inverse anchor square. -/
theorem val_anchor_inverse_lower {e f : Type*} [Fintype f] [DecidableEq f]
    (ν : AddValuation K (WithTop Γ)) (obs : f → e) (A : Matrix e f K) (Bi Ci : Matrix f f K)
    (hBi : Bi * A.submatrix obs id = 1) {b c : WithTop Γ}
    (hb : ∀ i j, b ≤ ν (Bi i j)) (hg : ∀ i j, c ≤ ν ((A * Ci) (obs i) j)) (i j : f) :
    b + c ≤ ν (Ci i j) := by
  have hmul : Bi * (A * Ci).submatrix obs id = Ci := by
    have he : (A * Ci).submatrix obs id = (A.submatrix obs id) * Ci := by
      ext i j
      rfl
    rw [he, ← Matrix.mul_assoc, hBi, one_mul]
  rw [← hmul]
  exact val_matrix_mul_lower ν Bi _ hb hg i j

/-- A uniformly bounded left inverse prevents the images of a fixed nonzero
column from having arbitrarily large values at a specialization. -/
theorem val_mulVec_no_kernel_limit {i : Type*} [Fintype i] [DecidableEq i]
    (ν : ℝ → AddValuation K (WithTop ℝ)) (A Ai : ℝ → Matrix i i K) (x : i → K)
    (hinv : ∀ h : ℝ, 0 ≤ h → Ai h * A h = 1) (a : ℝ)
    (ha : ∀ h : ℝ, 0 ≤ h → ∀ j k, (a : WithTop ℝ) ≤ ν h (Ai h j k))
    (hx : ∀ j, x j ≠ 0 → ∃ b : ℝ, ∀ h : ℝ, 0 ≤ h → val0 (ν h) (x j) = b)
    (ht : ∀ B : ℝ, ∃ h : ℝ, 0 ≤ h ∧ ∀ j, (B : WithTop ℝ) ≤ ν h ((A h *ᵥ x) j)) :
    x = 0 := by
  funext j
  by_contra hn
  obtain ⟨b, hb⟩ := hx j hn
  obtain ⟨h, h₀, hB⟩ := ht (b - a + 1)
  have hv := val_mulVec_lower (ν h) (Ai h) (A h *ᵥ x) (ha h h₀) hB j
  rw [mulVec_mulVec, hinv h h₀, one_mulVec, ← coe_val0 (ν h) hn, hb h h₀,
    ← WithTop.coe_add] at hv
  exact (by linarith [WithTop.coe_le_coe.mp hv] : False)

section Determinant

variable {F : Type*} [Field F]

private theorem val_finset_prod {ι : Type*} (ν : AddValuation F (WithTop ℝ))
    (s : Finset ι) (f : ι → F) : ν (∏ i ∈ s, f i) = ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ν.map_mul, ih]

/-- A lower bound for all entries bounds each summand of the determinant. -/
theorem val_det_lower {i : Type*} [Fintype i] [DecidableEq i]
    (ν : AddValuation F (WithTop ℝ)) (B : Matrix i i F) {c : WithTop ℝ}
    (hc : ∀ j k, c ≤ ν (B j k)) : Fintype.card i • c ≤ ν B.det := by
  rw [det_apply']
  apply ν.map_le_sum
  intro σ _
  have hs : ν (((Equiv.Perm.sign σ : ℤ) : F)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [ν.map_mul, hs, zero_add, val_finset_prod]
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset i))
    (fun j _ => hc (σ j) j)

/-- A lower entrywise bound for an inverse gives an upper bound for the finite
value of the original determinant. -/
theorem val0_det_le_of_inverse_lower {i : Type*} [Fintype i] [DecidableEq i]
    (ν : AddValuation F (WithTop ℝ)) (B Bi : Matrix i i F) (hB : Bi * B = 1)
    (c : ℝ) (hc : ∀ j k, (c : WithTop ℝ) ≤ ν (Bi j k)) :
    val0 ν B.det ≤ -(Fintype.card i • c) := by
  have he : Bi.det * B.det = 1 := by rw [← det_mul, hB, det_one]
  have hn : Bi.det * B.det ≠ 0 := by rw [he]; exact one_ne_zero
  have hBi := left_ne_zero_of_mul hn
  have hB' := right_ne_zero_of_mul hn
  have hsum := val0_mul ν hBi hB'
  rw [he, val0_one] at hsum
  have hl := val_det_lower ν Bi hc
  rw [← WithTop.coe_nsmul, ← coe_val0 ν hBi] at hl
  exact (by linarith [WithTop.coe_le_coe.mp hl])

end Determinant

end Counting
