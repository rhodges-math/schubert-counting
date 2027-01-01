module

public import SchubertCounting.Paper.CountingConormalSchemeTrace

/-! # Lemma 2.4: the conormal locus

The closed subscheme `𝒵` of `T*(Fl(n)^r)` cut out by the trace-conormal, balancing and
nilpotence equations detects failures of transversality over every tuple of reference flags,
and every irreducible component of `𝒵` has dimension at most `r dim Fl(n)`.
-/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties FlagVarieties.Foundations
open Schubert.Geometry

noncomputable section

universe u
variable (k : Type u) [Field k] {ι : Type u} [Fintype ι] {n : ℕ}

/-- **Lemma 2.4.** Let `𝒵` be the closed subscheme of the product of the flag schemes and the
endomorphism spaces whose points over a field `K ⊇ k` are the tuples `(E^a_•, C_a)` with
`C_a` in the conormal space of `E^a_•` (trace pairing with its stabilizer), `∑ C_a = 0` and
`C_{a_1} ⋯ C_{a_n} = 0` for all `a_1, …, a_n` (`conormalScheme_trace_locus`).
(i) For fixed reference flags `E^a_•` over `K`, some Schubert cells, one for each flag, fail to
meet transversely at a common point `F•` (the normal map at `F•` is not surjective) if and only
if there are `C_a`, not all zero, with `(E^a_•, C_a) ∈ 𝒵`.
(ii) Over a perfect field (in particular an algebraically closed one), every irreducible
component of `𝒵` has dimension at most `r dim Fl(n)`. -/
theorem conormal_bound [PerfectField k] :
    IsClosedImmersion (conormalSchemeι (ι := ι) (n := n) k) ∧
      (∀ (K : Type u) [Field K] [Algebra k K] (E : ι → CompleteFlag K n)
          (C : ι → Module.End K (CoordinateSpace K n)),
        (∃ p : Spec (CommRingCat.of K) ⟶ conormalScheme (ι := ι) (n := n) k,
          p ≫ conormalSchemeι (ι := ι) (n := n) k =
            (conormalAmbientPoint (k := k) (fun a => RingFlag.ofFieldFlag (E a))
              (fun a => LinearMap.toMatrix' (C a))).left) ↔
          (∀ a A, A ∈ flagStabilizer (E a) →
            LinearMap.trace K (CoordinateSpace K n) (C a * A) = 0) ∧
            (∑ a, C a) = 0 ∧ ∀ w : List ι, w.length = n → (w.map C).prod = 0) ∧
      (∀ (K : Type u) [Field K] [Algebra k K] (E : ι → CompleteFlag K n),
        (∃ F : CompleteFlag K n, ¬ Function.Surjective (schubertNormalMap F E)) ↔
          ∃ C : ι → Module.End K (CoordinateSpace K n), (∃ a, C a ≠ 0) ∧
            ∃ p : Spec (CommRingCat.of K) ⟶ conormalScheme (ι := ι) (n := n) k,
              p ≫ conormalSchemeι (ι := ι) (n := n) k =
                (conormalAmbientPoint (k := k) (fun a => RingFlag.ofFieldFlag (E a))
                  (fun a => LinearMap.toMatrix' (C a))).left) ∧
      ∀ Z ∈ irreducibleComponents (conormalScheme (ι := ι) (n := n) k),
        topologicalKrullDim Z ≤
          (Fintype.card ι : WithBot ℕ∞) * topologicalKrullDim (FlagScheme k n) :=
  ⟨inferInstance, fun _ _ _ E C => conormalScheme_trace_locus (k := k) E C,
    fun _ _ _ E => schubert_failure_iff_conormal_point (k := k) E,
    fun _ hZ => conormalScheme_component_dimension_le k hZ⟩

end

end Counting
