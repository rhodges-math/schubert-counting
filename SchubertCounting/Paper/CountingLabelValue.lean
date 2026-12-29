import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.PiLex

/-!
# The valuation `ν` on polynomials (§2.6)

The parameters `q = (q_1, …, q_d)` get values `ν q_i = W_i ∈ ℚ^N`, ordered lexicographically.
* `expVal W α = ∑ α_i W_i`, the value of the monomial `q^α`; `rowVal W α` for an integer row.
* `polyVec W f`: the value of a nonzero polynomial over `ℂ`, the least value of a monomial of
  its support (§2.6), as a vector of `ℚ^N` (`0` at `0`).
* `lowExp W f`: an exponent of least value; it is unique when the `W_i` are linearly
  independent (`expVal_injective`), and then the other monomials have strictly larger values
  (`polyVec_lt_expVal`).
-/

namespace Counting

open MvPolynomial

variable {d b : ℕ}

/-- The value `α · W = ∑ α_i W_i` of the monomial `q^α` when `ν q_i = W_i`. -/
def expVal (W : Fin d → Fin b → ℚ) (α : Fin d →₀ ℕ) : Fin b → ℚ := ∑ i, (α i : ℚ) • W i

/-- The value `α · W = ∑ α_i W_i` of the Laurent monomial `q^α` with an integer row `α`. -/
def rowVal (W : Fin d → Fin b → ℚ) (α : Fin d → ℤ) : Fin b → ℚ := ∑ i, (α i : ℚ) • W i

/-- **The valuation `ν` on a nonzero polynomial** (§2.6): the least value of a monomial of its
support, as a vector of `ℚ^N` in the lexicographic order (`0` for the zero polynomial). -/
noncomputable def polyVec (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) : Fin b → ℚ :=
  if h : f.support.Nonempty then ofLex (f.support.inf' h fun α => toLex (expVal W α)) else 0

/-- The least value is attained on the support. -/
theorem exists_polyVec (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    ∃ α ∈ f.support, expVal W α = polyVec W f := by
  have h : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_inf' h fun α => toLex (expVal W α)
  refine ⟨α, hα, ?_⟩
  simp only [polyVec, h, ↓reduceDIte, he]
  rfl

/-- The least value is at most the value of every monomial of the support. -/
theorem polyVec_le (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} {α : Fin d →₀ ℕ}
    (hα : α ∈ f.support) : toLex (polyVec W f) ≤ toLex (expVal W α) := by
  have h : f.support.Nonempty := ⟨α, hα⟩
  simp only [polyVec, h, ↓reduceDIte, toLex_ofLex]
  exact Finset.inf'_le _ hα

open Classical in
/-- An exponent of least value in the support (`0` for the zero polynomial). -/
noncomputable def lowExp (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) : Fin d →₀ ℕ :=
  if hf : f = 0 then 0 else Classical.choose (exists_polyVec W hf)

/-- The exponent of least value lies in the support. -/
theorem lowExp_mem (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    lowExp W f ∈ f.support := by
  simp only [lowExp, hf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_polyVec W hf)).1

/-- The exponent of least value has the least value. -/
theorem expVal_lowExp (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    expVal W (lowExp W f) = polyVec W f := by
  simp only [lowExp, hf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_polyVec W hf)).2

/-- The value of a monomial is an integer row value. -/
theorem expVal_eq_rowVal (W : Fin d → Fin b → ℚ) (α : Fin d →₀ ℕ) :
    expVal W α = rowVal W fun i => (α i : ℤ) := by
  simp only [expVal, rowVal, Int.cast_natCast]

/-- The value of a quotient of monomials is the difference of their values. -/
theorem rowVal_sub (W : Fin d → Fin b → ℚ) (α β : Fin d → ℤ) :
    rowVal W (α - β) = rowVal W α - rowVal W β := by
  simp only [rowVal, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

/-- Integer row values are determined by the row when the values are independent. -/
theorem rowVal_injective {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W) :
    Function.Injective (rowVal W) := by
  intro α β h
  have h0 : ∑ i, ((α i : ℚ) - β i) • W i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  have := Fintype.linearIndependent_iff.1 hW _ h0
  funext i
  exact_mod_cast sub_eq_zero.1 (this i)

/-- Monomial values are determined by the exponent when the values are independent. -/
theorem expVal_injective {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W) :
    Function.Injective (expVal W) := by
  intro α β h
  rw [expVal_eq_rowVal, expVal_eq_rowVal] at h
  have := rowVal_injective hW h
  ext i
  exact_mod_cast congrFun this i

/-- With independent values, every other monomial of the support has a strictly larger
value: the lowest term is unique. -/
theorem polyVec_lt_expVal {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W)
    {f : MvPolynomial (Fin d) ℂ} {α : Fin d →₀ ℕ} (hα : α ∈ f.support)
    (hne : α ≠ lowExp W f) : toLex (polyVec W f) < toLex (expVal W α) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hα
  refine lt_of_le_of_ne (polyVec_le W hα) fun h => hne ?_
  refine expVal_injective hW ?_
  rw [expVal_lowExp W hf]
  exact (toLex_inj.1 h).symm

/-- Integer row values lie in the span of the values. -/
theorem rowVal_mem_span (W : Fin d → Fin b → ℚ) (α : Fin d → ℤ) :
    rowVal W α ∈ Submodule.span ℚ (Set.range W) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Values of polynomials lie in the span of the values. -/
theorem polyVec_mem_span (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) :
    polyVec W f ∈ Submodule.span ℚ (Set.range W) := by
  by_cases hf : f = 0
  · subst hf
    simp only [polyVec, MvPolynomial.support_zero, Finset.not_nonempty_empty, ↓reduceDIte]
    exact Submodule.zero_mem _
  · rw [← expVal_lowExp W hf, expVal_eq_rowVal]
    exact rowVal_mem_span W _

end Counting
