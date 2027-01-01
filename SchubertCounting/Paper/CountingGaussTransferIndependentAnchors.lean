module

public import SchubertCounting.Paper.CountingGaussTransferTensor
public import SchubertCounting.Paper.CountingGaussTransferMarkedEndpoint
public import Mathlib.RingTheory.Localization.Integer

/-!
# Gauss bounds with independent anchor coordinates

A rational dependence on other variables does not permit cancellation
between distinct anchor coordinates. This statement works for arbitrary
disjoint variable families and all choices of costs.
-/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial

variable {F σ ι τ : Type*} [Field F] [Fintype σ] [Fintype ι] [Fintype τ]

local notation "P" t => (MvPolynomial t F)
local notation "RF" t => (FractionRing (MvPolynomial t F))

omit [Fintype σ] [Fintype ι] [Fintype τ] in
private theorem renameFraction_inl_comp (f : σ → τ) (g : ι → τ)
    (hfg : Function.Injective (Sum.elim f g)) (hf : Function.Injective f) :
    (renameFraction (F := F) (Sum.elim f g) hfg).comp
      (renameFraction Sum.inl Sum.inl_injective) = renameFraction f hf := by
  apply IsFractionRing.ringHom_ext (A := P σ)
  intro p
  simp [rename_rename]

omit [Fintype τ] in
private theorem weightedGaussFrac_separate_sum_le_term (ν : AddValuation F (WithTop ℝ))
    (w : ((σ ⊕ ι) →₀ ℕ) →+ ℝ) (x : ι → RF σ) (i : ι) :
    let e : (RF σ) →+* RF (σ ⊕ ι) := renameFraction Sum.inl Sum.inl_injective
    let a (j : ι) := e (x j) * algebraMap (P (σ ⊕ ι)) (RF (σ ⊕ ι)) (X (Sum.inr j))
    weightedGaussFrac ν w (∑ j, a j) ≤ weightedGaussFrac ν w (a i) := by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (P σ)) x
  choose p hp using hq
  have hx (j : ι) : x j = IsLocalization.mk' (RF σ) (p j) q := by
    apply (IsLocalization.eq_mk'_iff_mul_eq).mpr
    have hj := (hp j).symm
    rwa [Algebra.smul_def, mul_comm] at hj
  let e : (RF σ) →+* RF (σ ⊕ ι) := renameFraction Sum.inl Sum.inl_injective
  have he (j : ι) :
      e (x j) = algebraMap (P (σ ⊕ ι)) (RF (σ ⊕ ι)) (rename Sum.inl (p j)) /
       algebraMap (P (σ ⊕ ι)) (RF (σ ⊕ ι)) (rename Sum.inl (q : P σ)) := by
    rw [hx, IsFractionRing.mk'_eq_div, map_div₀]
    simp only [e, renameFraction_algebraMap]
  change weightedGaussFrac ν w (∑ j, e (x j) * _) ≤ weightedGaussFrac ν w (e (x i) * _)
  simp only [he]
  exact weightedGaussFrac_anchored_sum_le_term ν w p _ i

/-- The value of a rational sum linear in independent extra coordinates is
at most the value of each summand. -/
theorem weightedGaussFrac_indep_sum_le_term (ν : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (f : σ → τ) (g : ι → τ)
    (hfg : Function.Injective (Sum.elim f g)) (hf : Function.Injective f)
    (x : ι → RF σ) (i : ι) :
    let e : (RF σ) →+* RF τ := renameFraction f hf
    let a (j : ι) := e (x j) * algebraMap (P τ) (RF τ) (X (g j))
    weightedGaussFrac ν w (∑ j, a j) ≤ weightedGaussFrac ν w (a i) := by
  let k := Sum.elim f g
  let w₀ := w.comp (Finsupp.mapDomain.addMonoidHom k)
  let e₀ : (RF σ) →+* RF (σ ⊕ ι) := renameFraction Sum.inl Sum.inl_injective
  let e₁ : (RF (σ ⊕ ι)) →+* RF τ := renameFraction k hfg
  let e : (RF σ) →+* RF τ := renameFraction f hf
  let a₀ (j : ι) := e₀ (x j) * algebraMap (P (σ ⊕ ι)) (RF (σ ⊕ ι)) (X (Sum.inr j))
  let a (j : ι) := e (x j) * algebraMap (P τ) (RF τ) (X (g j))
  have he (j : ι) : e₁ (e₀ (x j)) = e (x j) :=
    DFunLike.congr_fun (renameFraction_inl_comp f g hfg hf) (x j)
  have ha (j : ι) : e₁ (a₀ j) = a j := by
    simp only [a₀, map_mul, he, e₁, renameFraction_algebraMap, rename_X, k]
    rfl
  have hsum : e₁ (∑ j, a₀ j) = ∑ j, a j := by simp only [map_sum, ha]
  have h₀ : weightedGaussFrac ν w₀ (∑ j, a₀ j) ≤ weightedGaussFrac ν w₀ (a₀ i) :=
    weightedGaussFrac_separate_sum_le_term ν w₀ x i
  have hv (y : RF (σ ⊕ ι)) : weightedGaussFrac ν w (e₁ y) = weightedGaussFrac ν w₀ y :=
    weightedGaussFrac_rename_of_costs k hfg ν w w₀ (fun _ => rfl) y
  change weightedGaussFrac ν w (∑ j, a j) ≤ weightedGaussFrac ν w (a i)
  rw [← hsum, ← ha, hv, hv]
  exact h₀

end Counting.GaussSeries
