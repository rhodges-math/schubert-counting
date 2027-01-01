module

public import SchubertCounting.ReductiveGroups.Lie.Exponential.NilpotentExponentialConjugation
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Invariant subspaces of a finite exponential -/

@[expose] public section

noncomputable section

namespace ReductiveGroups

variable {K : Type*} [Field K] [CharZero K]

/-- The finite exponential of a nilpotent endomorphism preserves each invariant subspace. -/
theorem endomorphismExponential_preserves {V : Type*} [AddCommGroup V] [Module K V]
    (X : Module.End K V) (hX : IsNilpotent X) (W : Submodule K V)
    (hW : ∀ v ∈ W, X v ∈ W) (t : K) (v : V) (hv : v ∈ W) :
    associativeExponential (K := K) (t • X) v ∈ W := by
  let _ : Algebra ℚ K := (Rat.castHom K).toAlgebra
  let _ : Module ℚ (Module.End K V) := Module.compHom _ (algebraMap ℚ K)
  have hpow : ∀ k : ℕ, ∀ w ∈ W, ((t • X) ^ k) w ∈ W := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp, LinearMap.smul_apply]
      exact W.smul_mem t (hW _ (ih w hw))
  obtain ⟨N, hN⟩ := hX.smul t
  change IsNilpotent.exp (t • X) v ∈ W
  rw [IsNilpotent.exp_eq_sum hN]
  simp only [LinearMap.sum_apply]
  exact W.sum_mem fun k _ ↦ W.smul_mem _ (hpow k v hv)

end ReductiveGroups
