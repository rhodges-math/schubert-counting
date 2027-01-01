module

public import SchubertCounting.Paper.CountingConormalCriterion

/-! # Dimensions of transverse Schubert normal intersections -/

@[expose] public section

namespace Counting

open Schubert.Geometry

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V

/-- The tangent quotient at a complete flag, in infinitesimal group coordinates. -/
abbrev FlagTangentQuotient (F : CompleteFlag K n) := End ⧸ flagStabilizer F

private theorem mem_ker_schubertNormalMap (F : CompleteFlag K n) (E : ι → CompleteFlag K n)
    (A : End) (hA : ∀ a, A ∈ flagStabilizer F ⊔ flagStabilizer (E a)) :
    A ∈ LinearMap.ker (schubertNormalMap F E) := by
  change schubertNormalMap F E A = 0
  funext a
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hA a)

private theorem stabilizer_le_ker_normal (F : CompleteFlag K n) (E : ι → CompleteFlag K n) :
    flagStabilizer F ≤ LinearMap.ker (schubertNormalMap F E) :=
  fun A hA => mem_ker_schubertNormalMap F E A fun a =>
    (le_sup_left : flagStabilizer F ≤ flagStabilizer F ⊔ flagStabilizer (E a)) hA

variable [Fintype ι]

private theorem normal_rank_nullity (F : CompleteFlag K n) (E : ι → CompleteFlag K n)
    (h : Function.Surjective (schubertNormalMap F E)) :
    (∑ a, Module.finrank K (SchubertNormal F (E a))) +
      Module.finrank K (LinearMap.ker (schubertNormalMap F E)) = Module.finrank K End := by
  let : ∀ a, Module K (SchubertNormal F (E a)) := fun a =>
    Submodule.Quotient.module (flagStabilizer F ⊔ flagStabilizer (E a))
  let : ∀ a, Module.Finite K (SchubertNormal F (E a)) := fun a =>
    inferInstanceAs (Module.Finite K (End ⧸ (flagStabilizer F ⊔ flagStabilizer (E a))))
  let : ∀ a, Module.Free K (SchubertNormal F (E a)) := fun a =>
    Module.Free.of_divisionRing K (SchubertNormal F (E a))
  let : Module K ((a : ι) → SchubertNormal F (E a)) :=
    Pi.module ι (fun a => SchubertNormal F (E a)) K
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := K) («V» := End)
    (V₂ := (a : ι) → SchubertNormal F (E a)) (schubertNormalMap F E)
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_pi_fintype] at hrank
  exact hrank

/-- For a transverse intersection the sum of the normal dimensions cannot exceed the
dimension of the ambient flag tangent space. -/
theorem schubert_normal_codim_le (F : CompleteFlag K n) (E : ι → CompleteFlag K n)
    (h : Function.Surjective (schubertNormalMap F E)) :
    (∑ a, Module.finrank K (SchubertNormal F (E a))) ≤
      Module.finrank K (FlagTangentQuotient F) := by
  have hrank := normal_rank_nullity F E h
  have hdim := (flagStabilizer F).finrank_quotient_add_finrank
  have hle := Submodule.finrank_mono (stabilizer_le_ker_normal F E)
  change Module.finrank K (FlagTangentQuotient F) + Module.finrank K (flagStabilizer F) =
    Module.finrank K End at hdim
  omega

/-- At expected dimension zero, the only infinitesimal common motions of the cells
are those already preserving the intersection flag. -/
theorem schubert_tangent_zero_of_normal (F : CompleteFlag K n) (E : ι → CompleteFlag K n)
    (h : Function.Surjective (schubertNormalMap F E))
    (hdim : (∑ a, Module.finrank K (SchubertNormal F (E a))) =
      Module.finrank K (FlagTangentQuotient F)) (A : End)
    (hA : ∀ a, A ∈ flagStabilizer F ⊔ flagStabilizer (E a)) :
    A ∈ flagStabilizer F := by
  have hrank := normal_rank_nullity F E h
  have hquot := (flagStabilizer F).finrank_quotient_add_finrank
  change Module.finrank K (FlagTangentQuotient F) + Module.finrank K (flagStabilizer F) =
    Module.finrank K End at hquot
  have heq : Module.finrank K (flagStabilizer F) =
      Module.finrank K (LinearMap.ker (schubertNormalMap F E)) := by omega
  rw [Submodule.eq_of_le_of_finrank_eq (stabilizer_le_ker_normal F E) heq]
  exact mem_ker_schubertNormalMap F E A hA

end Counting
