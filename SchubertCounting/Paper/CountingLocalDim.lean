import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Uniqueness of tangent lifts by counting dimensions

The tangent map `(v₁, v₂) ↦ v₁ - g_* v₂` at a solution is an isomorphism because both sides have
dimension `ℓ(w)`. The linear algebra behind every such step is `eq_of_mem_of_finrank_le`:
let `S ⊆ Ξ × Λ` be the space of pairs (chart directions, target directions) solving a
linearized equation, such that every target direction has a solution, and such that the
solutions with zero chart directions are detected by a linear map `θ` to a space `Θ` (a
stabilizer). If `dim Ξ + dim Θ ≤ dim Λ`, the solution over each target direction is unique.
-/

namespace Counting

open Module

/-- **Uniqueness of solutions by dimension.** If every `ν ∈ Λ` has a solution `(ξ, ν) ∈ S`,
the map `θ` is injective on the solutions with `ξ = 0`, and `dim Ξ + dim Θ ≤ dim Λ`, then the
solution over each `ν` is unique. -/
theorem eq_of_mem_of_finrank_le {K Ξ Λ Θ : Type*} [Field K] [AddCommGroup Ξ] [Module K Ξ]
    [AddCommGroup Λ] [Module K Λ] [AddCommGroup Θ] [Module K Θ] [FiniteDimensional K Ξ]
    [FiniteDimensional K Λ] [FiniteDimensional K Θ] (S : Submodule K (Ξ × Λ))
    (hsurj : ∀ ν, ∃ ξ, (ξ, ν) ∈ S) (θ : Ξ × Λ →ₗ[K] Θ)
    (hinj : ∀ s ∈ S, s.1 = 0 → θ s = 0 → s = 0)
    (hdim : finrank K Ξ + finrank K Θ ≤ finrank K Λ) {ξ ξ' : Ξ} {ν : Λ}
    (h : (ξ, ν) ∈ S) (h' : (ξ', ν) ∈ S) : ξ = ξ' := by
  set ψ : S →ₗ[K] Ξ × Θ := (LinearMap.prod (LinearMap.fst K Ξ Λ) θ).comp S.subtype
  set π : S →ₗ[K] Λ := (LinearMap.snd K Ξ Λ).comp S.subtype
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro s hs
    have e := Prod.ext_iff.1 (show ψ s = 0 from hs)
    exact Subtype.ext (hinj s.1 s.2 e.1 e.2)
  have hπ : Function.Surjective π := fun ν => by
    obtain ⟨ξ, hξ⟩ := hsurj ν
    exact ⟨⟨(ξ, ν), hξ⟩, rfl⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hψ
  have h2 := LinearMap.finrank_range_le π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top] at h2
  rw [finrank_prod] at h1
  have heq : finrank K S = finrank K Λ := le_antisymm (h1.trans hdim) h2
  have hπi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hπ
  have e : (⟨(ξ, ν), h⟩ : S) = ⟨(ξ', ν), h'⟩ := hπi rfl
  exact congrArg (fun s : S => s.1.1) e

/-- The dimension of a space of lists of `h × h` blocks. -/
theorem finrank_fun_blocks (K ι : Type*) [Field K] [Fintype ι] (h : ℕ) :
    finrank K (ι → Matrix (Fin h) (Fin h) K) = Fintype.card ι * (h * h) := by
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_matrix,
    Fintype.card_fin, finrank_self, mul_one]

end Counting
