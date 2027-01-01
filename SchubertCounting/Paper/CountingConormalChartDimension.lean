module

public import SchubertCounting.Paper.CountingConormalChartIdeal
public import SchubertCounting.Paper.CountingCotangentChartDimension
public import TauCeti.RingTheory.KrullDimension.Quotient

/-! # Dimension and the failure criterion for the conormal locus -/

@[expose] public section

namespace Counting

open Schubert Schubert.Geometry Topology
open scoped Matrix

noncomputable section

universe u

variable {k ι : Type u} [Field k] [Fintype ι] {n : ℕ}

local notation "Idx" => ConormalChartIndex ι n
local notation "Poly" => MvPolynomial Idx k

omit [Fintype ι] in
private theorem conormalChart_field_generators
    (w : ι → Equiv.Perm (Fin n)) (J : Ideal Poly) [J.IsPrime] :
    let L := FractionRing (Poly ⧸ J)
    let x := algebraMap Poly L ∘ MvPolynomial.X
    let G := conormalChartFrame w x
    let ξ := conormalChartCovector x
    IntermediateField.adjoin k
      (Set.range (fun p : ι × Fin n × Fin n => G p.1 p.2.1 p.2.2) ∪
        Set.range (fun p : ι × Fin n × Fin n => ξ p.1 p.2.1 p.2.2)) = ⊤ := by
  intro L x G ξ
  let F := IntermediateField.adjoin k
    (Set.range (fun p : ι × Fin n × Fin n => G p.1 p.2.1 p.2.2) ∪
      Set.range (fun p : ι × Fin n × Fin n => ξ p.1 p.2.1 p.2.2))
  have hX (p : Idx) : x p ∈ F := by
    cases p with
    | inl p =>
      obtain ⟨a, ⟨⟨i, j⟩, hij⟩⟩ := p
      have he : G a (w a i) j = x (.inl (a, ⟨(i, j), hij⟩)) := by
        rw [show G = conormalChartFrame w x from rfl, conormalChartFrame_apply]
        simp only [conormalChartUnipotent, Matrix.of_apply, hij, dite_eq_left]
      rw [← he]
      exact IntermediateField.subset_adjoin k _ (Or.inl ⟨(a, w a i, j), rfl⟩)
    | inr p =>
      obtain ⟨a, i, j⟩ := p
      exact IntermediateField.subset_adjoin k _ (Or.inr ⟨(a, i, j), rfl⟩)
  have hP (p : Poly) : algebraMap Poly L p ∈ F := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact F.algebraMap_mem a
    | add a b ha hb => rw [map_add]; exact F.add_mem ha hb
    | mul_X a i ha => rw [map_mul]; exact F.mul_mem ha (hX i)
  have hR (z : Poly ⧸ J) : algebraMap (Poly ⧸ J) L z ∈ F := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hP p
  apply top_unique
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (Poly ⧸ J) z
  exact F.div_mem (hR a) (hR b)

/-- Every integral closed subscheme of the conormal locus on a product of flag
charts has dimension at most the number of coordinates of that product. -/
theorem conormal_chart_prime_dimension_le [PerfectField k] (w : ι → Equiv.Perm (Fin n))
    (J : Ideal Poly) [J.IsPrime] (hJ : conormalChartIdeal k w ≤ J) :
    ringKrullDim (Poly ⧸ J) ≤
      (Fintype.card ι * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) : ℕ) := by
  let L := FractionRing (Poly ⧸ J)
  let f : Poly →+* L := algebraMap Poly L
  let x := f ∘ MvPolynomial.X
  let G := conormalChartFrame w x
  let ξ := conormalChartCovector x
  have hker : conormalChartIdeal k w ≤ RingHom.ker f := by
    intro p hp
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hp)
    change f p = 0
    change algebraMap (Poly ⧸ J) L (Ideal.Quotient.mk J p) = 0
    rw [hz, map_zero]
  have hC : FrameConormal G ξ := (conormalChartIdeal_le_ker_iff w f).mp hker
  have hdiag (a i) : G a (w a i) i = 1 :=
    (conormalChartFrame_apply w x a i i).trans ((conormalChartUnipotent_lower x a).2 i)
  have hup (a i j) (hij : i < j) : G a (w a i) j = 0 :=
    (conormalChartFrame_apply w x a i j).trans
      ((conormalChartUnipotent_lower x a).1 (OrderDual.toDual_lt_toDual.mpr hij))
  have h := conormal_pivot_frames_trdeg_le G ξ (conormalChartFrame_isUnit w x)
    w hdiag hup hC (conormalChart_field_generators w J)
  rw [ringKrullDim_eq_toNat_trdeg_fraction k (Poly ⧸ J)]
  exact_mod_cast h

/-- The topological bound holds for every irreducible subset of a conormal chart,
including each irreducible component of the closed locus. -/
theorem conormal_chart_dimension_le [PerfectField k] (w : ι → Equiv.Perm (Fin n))
    {Z : Set (PrimeSpectrum Poly)} (hZ : IsIrreducible Z)
    (hsub : Z ⊆ PrimeSpectrum.zeroLocus (conormalChartIdeal k w : Set Poly)) :
    topologicalKrullDim Z ≤
      (Fintype.card ι * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) : ℕ) := by
  let J := PrimeSpectrum.vanishingIdeal Z
  have : J.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hZ
  have hJ : conormalChartIdeal k w ≤ J :=
    (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal Z _).mp hsub
  have hcl : PrimeSpectrum.zeroLocus (J : Set Poly) = closure Z :=
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z
  calc
    topologicalKrullDim Z ≤ topologicalKrullDim (closure Z) :=
      (IsEmbedding.inclusion subset_closure).isInducing.topologicalKrullDim_le
    _ = ringKrullDim (Poly ⧸ J) := hcl ▸ Ideal.topologicalKrullDim_zeroLocus J
    _ ≤ _ := conormal_chart_prime_dimension_le w J hJ

end

end Counting
