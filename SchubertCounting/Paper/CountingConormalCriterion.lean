module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import SchubertCounting.Paper.CountingConormalTrace

/-! # Trace covectors and the Schubert normal spaces -/

@[expose] public section

namespace Counting

open Schubert.Geometry

variable {K : Type*} [Field K] {n : ℕ}
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V

private noncomputable def tracePair : LinearMap.BilinForm K End :=
  (LinearMap.mul K End).compr₂ (LinearMap.trace K V)

private theorem tracePair_apply (C A : End) :
    tracePair C A = LinearMap.trace K V (C * A) := rfl

private theorem tracePair_left (C : End) (h : ∀ A, tracePair C A = 0) : C = 0 := by
  classical
  let b := Pi.basisFun K (Fin n)
  apply (LinearMap.toMatrix b b).injective
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  obtain ⟨A, rfl⟩ := (LinearMap.toMatrix b b).surjective X
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    ← LinearMap.trace_eq_matrix_trace K b, ← LinearMap.trace_eq_matrix_trace K b,
    zero_mul, map_zero]
  exact h A

private theorem tracePair_nd : (tracePair : LinearMap.BilinForm K End).Nondegenerate :=
  ⟨tracePair_left, fun A h => tracePair_left A fun B => by
    rw [tracePair_apply, LinearMap.trace_mul_comm]
    exact h B⟩

private noncomputable def traceDual : End ≃ₗ[K] Module.Dual K End :=
  tracePair.toDual tracePair_nd

private theorem traceDual_apply (C A : End) :
    traceDual C A = LinearMap.trace K V (C * A) :=
  LinearMap.BilinForm.toDual_def tracePair_nd

/-- The normal quotient obtained from the two flag stabilizers at a Schubert cell point. -/
abbrev SchubertNormal (F E : CompleteFlag K n) :=
  End ⧸ (flagStabilizer F ⊔ flagStabilizer E)

/-- The map from infinitesimal group motions to the product of Schubert normal quotients. -/
def schubertNormalMap {ι : Type*} (F : CompleteFlag K n) (E : ι → CompleteFlag K n) :
    End →ₗ[K] ((a : ι) → SchubertNormal F (E a)) :=
  LinearMap.pi fun a => (flagStabilizer F ⊔ flagStabilizer (E a)).mkQ

/-- Failure of surjectivity of the normal map is equivalent to a nonzero trace relation
among covectors lowering the intersection flag and the respective reference flags. -/
theorem schubert_normal_obstruction {ι : Type*} [Fintype ι]
    (F : CompleteFlag K n) (E : ι → CompleteFlag K n) :
    ¬ Function.Surjective (schubertNormalMap F E) ↔
      ∃ C : ι → End, (∃ a, C a ≠ 0) ∧ (∑ a, C a) = 0 ∧
        ∀ a, LowersFlag (C a) F ∧ LowersFlag (C a) (E a) := by
  classical
  let S (a : ι) := flagStabilizer F ⊔ flagStabilizer (E a)
  let N := schubertNormalMap F E
  let lsum : ((a : ι) → Module.Dual K (SchubertNormal F (E a))) ≃ₗ[K]
      Module.Dual K ((a : ι) → SchubertNormal F (E a)) :=
    LinearMap.lsum K (fun a => SchubertNormal F (E a)) K
  constructor
  · intro hsurj
    have hrange : LinearMap.range N < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hsurj (LinearMap.range_eq_top.mp h)
    let : ∀ a, Module K (SchubertNormal F (E a)) := fun a => Submodule.Quotient.module (S a)
    let : Module K ((a : ι) → SchubertNormal F (E a)) :=
      Pi.module ι (fun a => SchubertNormal F (E a)) K
    obtain ⟨ψ, hψzero, hψ⟩ := Submodule.exists_le_ker_of_lt_top
      (K := K) («V» := (a : ι) → SchubertNormal F (E a)) (LinearMap.range N) hrange
    let Λ := lsum.symm ψ
    let C (a : ι) := traceDual.symm ((Λ a).comp (S a).mkQ)
    have hΛ (a : ι) (A : End) :
        Λ a ((S a).mkQ A) = LinearMap.trace K V (C a * A) := by
      rw [← traceDual_apply]
      exact (LinearMap.congr_fun (traceDual.apply_symm_apply ((Λ a).comp (S a).mkQ)) A).symm
    have hψeval (A : End) : ψ (N A) = ∑ a, Λ a ((S a).mkQ A) := by
      calc
        _ = lsum Λ (N A) := LinearMap.congr_fun (lsum.apply_symm_apply ψ).symm (N A)
        _ = _ := by
          simp only [lsum, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply]
          rfl
    have hlower (a : ι) (A : End) (hA : A ∈ S a) : LinearMap.trace K V (C a * A) = 0 := by
      rw [← hΛ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (S a)).mpr hA, map_zero]
    refine ⟨C, ?_, ?_, fun a => ⟨?_, ?_⟩⟩
    · by_contra! hall
      apply hψzero
      apply lsum.symm.injective
      change Λ = lsum.symm 0
      rw [map_zero]
      funext a
      apply LinearMap.ext
      intro q
      obtain ⟨A, rfl⟩ := (S a).mkQ_surjective q
      rw [hΛ, hall a, zero_mul, map_zero]
      rfl
    · apply tracePair_left
      intro A
      rw [tracePair_apply, Finset.sum_mul, map_sum]
      simp only [← hΛ, ← hψeval]
      exact hψ (show N A ∈ LinearMap.range N from ⟨A, rfl⟩)
    · exact (lowersFlag_iff_trace_annihilator (C a) F).mpr fun A hA =>
        hlower a A ((le_sup_left : flagStabilizer F ≤ S a) hA)
    · exact (lowersFlag_iff_trace_annihilator (C a) (E a)).mpr fun A hA =>
        hlower a A ((le_sup_right : flagStabilizer (E a) ≤ S a) hA)
  · rintro ⟨C, ⟨a, ha⟩, hsum, hlow⟩ hsurj
    have hdesc (b : ι) : S b ≤ LinearMap.ker (traceDual (C b)) := by
      apply sup_le
      · exact fun A hA => LinearMap.mem_ker.mpr
          ((lowersFlag_iff_trace_annihilator (C b) F).mp (hlow b).1 A hA)
      · exact fun A hA => LinearMap.mem_ker.mpr
          ((lowersFlag_iff_trace_annihilator (C b) (E b)).mp (hlow b).2 A hA)
    let Λ (b : ι) := (S b).liftQ (traceDual (C b)) (hdesc b)
    have hΛ (b : ι) (A : End) : Λ b ((S b).mkQ A) = LinearMap.trace K V (C b * A) :=
      LinearMap.congr_fun ((S b).liftQ_mkQ (traceDual (C b)) (hdesc b)) A
    have hψeval (A : End) : lsum Λ (N A) = 0 := by
      simp only [lsum, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, N, schubertNormalMap, LinearMap.pi_apply]
      change (∑ b, Λ b ((S b).mkQ A)) = 0
      simp only [hΛ]
      rw [← map_sum, ← Finset.sum_mul, hsum, zero_mul, map_zero]
    have hzero : lsum Λ = lsum 0 := by
      apply LinearMap.ext
      intro q
      obtain ⟨A, rfl⟩ := hsurj q
      change lsum Λ (N A) = lsum 0 (N A)
      rw [map_zero, LinearMap.zero_apply]
      exact hψeval A
    apply ha
    apply tracePair_left
    intro A
    rw [tracePair_apply, ← hΛ]
    have hΛzero := lsum.injective hzero
    rw [show Λ a = 0 from congrFun hΛzero a, LinearMap.zero_apply]

/-- Eliminating the intersection flag yields the length-dimension equations
for the conormal obstruction. -/
theorem exists_schubert_failure_iff {ι : Type*} [Fintype ι]
    (E : ι → CompleteFlag K n) :
    (∃ F : CompleteFlag K n, ¬ Function.Surjective (schubertNormalMap F E)) ↔
      ∃ C : ι → End, (∃ a, C a ≠ 0) ∧ (∑ a, C a) = 0 ∧
        (∀ a, LowersFlag (C a) (E a)) ∧
        ∀ w : List ι, w.length = n → (w.map C).prod = 0 := by
  constructor
  · rintro ⟨F, h⟩
    obtain ⟨C, hC, hs, hlow⟩ := (schubert_normal_obstruction F E).mp h
    exact ⟨C, hC, hs, fun a => (hlow a).2,
      (exists_flag_iff_zero_products C).mp ⟨F, fun a => (hlow a).1⟩⟩
  · rintro ⟨C, hC, hs, hE, hw⟩
    obtain ⟨F, hF⟩ := (exists_flag_iff_zero_products C).mpr hw
    exact ⟨F, (schubert_normal_obstruction F E).mpr ⟨C, hC, hs, fun a => ⟨hF a, hE a⟩⟩⟩

end Counting
