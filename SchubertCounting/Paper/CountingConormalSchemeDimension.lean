module

public import SchubertCounting.Paper.CountingConormalLocus
public import SchubertCounting.Paper.CountingFlagPivotDimension
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Dimension of the conormal locus through its open pivot charts -/

@[expose] public section

open AlgebraicGeometry FlagVarieties Order Schubert Topology

namespace Counting

universe u

variable {k ι : Type u} [Field k] [PerfectField k] [Fintype ι] {n : ℕ}

local notation "P" => MvPolynomial (ConormalChartIndex ι n) k

/-- The closed conormal locus in each pivot chart has dimension at most the
dimension of the corresponding reference-flag product. -/
theorem conormal_chart_ring_dimension_le (w : ι → Equiv.Perm (Fin n)) :
    ringKrullDim (P ⧸ conormalChartIdeal k w) ≤
      (Fintype.card ι * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) : ℕ) := by
  rw [ringKrullDim_quotient, Order.krullDim]
  apply iSup_le
  intro s
  let J : Ideal P := s.head.val.asIdeal
  have : J.IsPrime := s.head.val.isPrime
  have hJ : conormalChartIdeal k w ≤ J := s.head.prop
  let t : LTSeries (PrimeSpectrum.zeroLocus (J : Set P)) :=
    ⟨s.length, fun i => ⟨(s i).val, s.monotone (Fin.zero_le i)⟩, fun i => s.step i⟩
  have hlen : (s.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum.zeroLocus (J : Set P)) :=
    t.length_le_krullDim
  rw [← ringKrullDim_quotient J] at hlen
  exact hlen.trans (conormal_chart_prime_dimension_le w J hJ)

/-- A conormal locus presented by the open pivot charts satisfies the global
Krull dimension bound. The right-hand side uses the complete flag scheme's
Krull dimension. -/
theorem conormal_dimension_of_pivot_cover {Z : Scheme.{u}}
    (chart : ∀ w : ι → Equiv.Perm (Fin n), Spec (.of (P ⧸ conormalChartIdeal k w)) ⟶ Z)
    [∀ w, IsOpenImmersion (chart w)] (cover : ∀ z, ∃ w, z ∈ Set.range (chart w)) :
    topologicalKrullDim Z ≤ (Fintype.card ι : WithBot ℕ∞) *
        topologicalKrullDim (FlagScheme k n) := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun w => chart w)
    (fun w => (chart w).isOpenEmbedding) cover, flagScheme_dimension, ← Nat.cast_mul]
  apply iSup_le
  intro w
  change topologicalKrullDim (PrimeSpectrum (P ⧸ conormalChartIdeal k w)) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact conormal_chart_ring_dimension_le w

end Counting
