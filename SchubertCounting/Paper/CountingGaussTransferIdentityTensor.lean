module

public import SchubertCounting.Paper.CountingGaussTransferIndependentAnchors
public import SchubertCounting.SkewFields.Systems
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Identity tensor factors and independent anchors

Tensoring an incidence square with a nonempty identity factor preserves
invertibility. An independent linear anchor sum attains the minimum of
its summand values.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial SkewFields
open scoped Kronecker

variable {F a j : Type*} [Field F] [Fintype a] [DecidableEq a] [Fintype j] [DecidableEq j]

/-- Tensoring square matrices with an identity matrix is a ring homomorphism. -/
def tensorIdentityHom : Matrix a a F →+* Matrix (a × j) (a × j) F where
  toFun A := A ⊗ₖ (1 : Matrix j j F)
  map_one' := one_kronecker_one
  map_zero' := zero_kronecker _
  map_add' _ _ := add_kronecker _ _ _
  map_mul' A B := by rw [← mul_kronecker_mul, one_mul]

/-- A nonempty identity tensor factor detects scalar singularity. -/
theorem isUnit_tensorIdentity_iff [Nonempty j] (A : Matrix a a F) :
    IsUnit (A ⊗ₖ (1 : Matrix j j F)) ↔ IsUnit A := by
  refine ⟨?_, fun h => h.map (tensorIdentityHom (F := F) (a := a) (j := j))⟩
  intro hA
  rw [isUnit_iff_mulVec_eq_zero] at hA ⊢
  intro x hx
  let y : a × j → F := x ∘ Prod.fst
  have hAy : (A ⊗ₖ (1 : Matrix j j F)) *ᵥ y = 0 := by
    funext i
    change (∑ k : a × j, ((A ⊗ₖ (1 : Matrix j j F)) i k) * x k.1) = 0
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    have h₁ : ∀ k : a, (∑ l : j, (A i.1 k * (if i.2 = l then 1 else 0)) * x k) =
        A i.1 k * x k := by
      intro k
      rw [Finset.sum_eq_single i.2]
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · simp
    simp_rw [h₁]
    exact congrFun hx i.1
  obtain ⟨k⟩ := (inferInstance : Nonempty j)
  exact funext fun i => congrFun (hA y hAy) (i, k)

section Anchors

variable {σ ι τ : Type*} [Fintype σ] [Fintype ι] [Fintype τ]

/-- The minimum formula for a rational linear combination of independent
coordinates. -/
theorem weightedGaussFrac_independent_sum_eq_inf (ν₀ : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (f : σ → τ) (g : ι → τ)
    (hfg : Function.Injective (Sum.elim f g)) (hf : Function.Injective f)
    (x : ι → FractionRing (MvPolynomial σ F)) :
    let e : FractionRing (MvPolynomial σ F) →+* FractionRing (MvPolynomial τ F) :=
      renameFraction f hf
    let t (j : ι) :=
        e (x j) * algebraMap (MvPolynomial τ F) (FractionRing (MvPolynomial τ F)) (X (g j))
    weightedGaussFrac ν₀ w (∑ j, t j) = Finset.univ.inf fun j => weightedGaussFrac ν₀ w (t j) := by
  dsimp
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    exact fun j _ => weightedGaussFrac_indep_sum_le_term ν₀ w f g hfg hf x j
  · exact (weightedGaussFrac ν₀ w).map_le_sum fun _ h => Finset.inf_le h

end Anchors

end Counting.GaussSeries
