module

public import SchubertCounting.Paper.CountingSchubertTransverseNormal

/-! # Tangent rigidity for partial Schubert normal intersections -/

@[expose] public section

namespace Counting

open Schubert.Geometry

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V

/-- The tangent quotient at a partial flag, in infinitesimal group coordinates. -/
abbrev PartialFlagTangentQuotient (P : Set (Submodule K V)) := End ⧸ chainStabilizer P

/-- If all partial Schubert normals span the ambient tangent dimension and the
combined normal map is surjective, every common motion preserves the partial flag. -/
theorem partial_schubert_tangent_zero_of_normal (P : Set (Submodule K V))
    (E : ι → CompleteFlag K n)
    (h : Function.Surjective (partialSchubertNormalMap P E))
    (hdim : (∑ a, Module.finrank K (End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a)))) =
      Module.finrank K (PartialFlagTangentQuotient P))
    (A : End) (hA : ∀ a, A ∈ chainStabilizer P ⊔ flagStabilizer (E a)) :
    A ∈ chainStabilizer P := by
  let S (a : ι) := chainStabilizer P ⊔ flagStabilizer (E a)
  let : ∀ a, Module K (End ⧸ S a) := fun a => Submodule.Quotient.module (S a)
  let : ∀ a, Module.Finite K (End ⧸ S a) := fun a =>
    inferInstanceAs (Module.Finite K (End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a))))
  let : ∀ a, Module.Free K (End ⧸ S a) := fun a =>
    Module.Free.of_divisionRing K (End ⧸ S a)
  let : Module K ((a : ι) → End ⧸ S a) := Pi.module ι (fun a => End ⧸ S a) K
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := K) («V» := End)
    (V₂ := (a : ι) → End ⧸ S a) (partialSchubertNormalMap P E)
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_pi_fintype] at hrank
  have hquot := (chainStabilizer P).finrank_quotient_add_finrank
  change Module.finrank K (PartialFlagTangentQuotient P) +
    Module.finrank K (chainStabilizer P) = Module.finrank K End at hquot
  have hker {B : End} (hB : ∀ a, B ∈ S a) :
      B ∈ LinearMap.ker (partialSchubertNormalMap P E) := by
    change partialSchubertNormalMap P E B = 0
    exact funext fun a => (Submodule.Quotient.mk_eq_zero (S a)).mpr (hB a)
  have hle : chainStabilizer P ≤ LinearMap.ker (partialSchubertNormalMap P E) :=
    fun _ hB => hker fun a => (le_sup_left : chainStabilizer P ≤ S a) hB
  have hr : Module.finrank K (chainStabilizer P) =
      Module.finrank K (LinearMap.ker (partialSchubertNormalMap P E)) := by
    change (∑ a, Module.finrank K (End ⧸ (chainStabilizer P ⊔ flagStabilizer (E a)))) +
      Module.finrank K (LinearMap.ker (partialSchubertNormalMap P E)) =
        Module.finrank K End at hrank
    omega
  rw [Submodule.eq_of_le_of_finrank_eq hle hr]
  exact hker hA

end Counting
