module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Tower
public import SchubertCounting.Paper.CountingResidueLabelSystem
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-! # Normalized Cramer equations under extension of scalars -/

@[expose] public section

namespace Counting

open MvPolynomial

variable {σ ι R k K : Type*} [Fintype ι] [CommRing R] [Field k] [Field K]
  [Algebra k K] [Algebra R K]

private theorem aeval_scaled_substitution {S : Type*} [CommRing S] [Algebra K S] [Algebra k S]
    [IsScalarTower k K S] (r : σ → K) (x : σ → S) (P : MvPolynomial σ k) :
    aeval x (aeval (fun j => C (r j) * X j) P) =
      aeval (fun j => algebraMap K S (r j) * x j) P := by
  change ((aeval x : MvPolynomial σ K →ₐ[K] S).restrictScalars k)
    (aeval (fun j => C (r j) * X j) P) = _
  rw [comp_aeval_apply]
  simp only [AlgHom.restrictScalars_apply, map_mul, aeval_C, aeval_X]

/-- The normalized equation, specified by its evaluations in the fraction field, can also
be evaluated over algebra extensions such as the dual numbers. -/
theorem aeval_normalized_cramer_over [Infinite K] {S : Type*} [CommRing S] [Algebra K S]
    [Algebra k S] [IsScalarTower k K S] [Algebra R S] [IsScalarTower R K S]
    (r : σ → K) (D : MvPolynomial σ k) (N : ι → MvPolynomial σ k) (c : ι → K)
    (E : MvPolynomial σ R) (hD : aeval r D ≠ 0)
    (hE : ∀ x : σ → K, aeval x E =
      (aeval (fun j => r j * x j) D - ∑ i, c i * aeval (fun j => r j * x j) (N i)) / aeval r D)
    (x : σ → S) :
    aeval x E * algebraMap K S (aeval r D) =
      aeval (fun j => algebraMap K S (r j) * x j) D -
        ∑ i, algebraMap K S (c i) * aeval (fun j => algebraMap K S (r j) * x j) (N i) := by
  let sub : MvPolynomial σ k →ₐ[k] MvPolynomial σ K := aeval (fun j => C (r j) * X j)
  have hp : E.map (algebraMap R K) * C (aeval r D) =
      sub D - ∑ i, C (c i) * sub (N i) := by
    apply MvPolynomial.funext
    intro y
    change aeval y (_ * _) = aeval y (_ - _)
    simp only [map_mul, map_sub, map_sum, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      aeval_map_algebraMap, sub, aeval_scaled_substitution]
    have he := congrArg (fun t : K => t * aeval r D) (hE y)
    rw [div_mul_cancel₀ _ hD] at he
    exact he
  have h := congrArg (aeval x : MvPolynomial σ K →ₐ[K] S) hp
  simpa only [map_mul, map_sub, map_sum, aeval_C, aeval_map_algebraMap, sub,
    aeval_scaled_substitution] using h

end Counting
