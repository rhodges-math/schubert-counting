module

public import SchubertCounting.Paper.CountingLocalDim
public import SchubertCounting.Paper.CountingThirdFlag

/-!
# Unique solutions of linearized flag equations modulo `𝔟⁺`

The tangent maps at the local solutions have the shape: chart directions `ξ` and a target
direction `ν` with `Φ ξ = N(ν) M + M β`, `β` upper. `eq_of_solution_of_finrank_le` specializes
`eq_of_mem_of_finrank_le` to this shape: if every `ν` has a solution, and `ν` is detected on the
stabilizer `N(ν) M ∈ M 𝔟⁺` by a linear map `θ` to a space `Θ` with
`dim Ξ + dim Θ ≤ dim Λ`, then `ξ` is unique.
-/

@[expose] public section

namespace Counting

open Module

variable {K : Type*} [Field K] {n h : ℕ}

/-- **Unique chart directions for each target direction** (the dimension count at the local
solutions). -/
theorem eq_of_solution_of_finrank_le {Ξ Λ Θ : Type*} [AddCommGroup Ξ] [Module K Ξ]
    [AddCommGroup Λ] [Module K Λ] [AddCommGroup Θ] [Module K Θ] [FiniteDimensional K Ξ]
    [FiniteDimensional K Λ] [FiniteDimensional K Θ]
    (Φ : Ξ →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K))
    (E : Λ →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K))
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K))
    (hsurj : ∀ ν, ∃ ξ β, IsUpper β ∧ Φ ξ = E ν * M + M * β) (θ : Λ →ₗ[K] Θ)
    (hfib : ∀ ν β, IsUpper β → E ν * M + M * β = 0 → θ ν = 0 → ν = 0)
    (hdim : finrank K Ξ + finrank K Θ ≤ finrank K Λ) {ν : Λ} {ξ ξ' : Ξ}
    {β β' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hβ : IsUpper β)
    (hβ' : IsUpper β') (e : Φ ξ = E ν * M + M * β) (e' : Φ ξ' = E ν * M + M * β') :
    ξ = ξ' := by
  let S : Submodule K (Ξ × Λ) :=
    { carrier := {s | ∃ β, IsUpper β ∧ Φ s.1 = E s.2 * M + M * β}
      add_mem' := by
        rintro s t ⟨β₁, h₁, e₁⟩ ⟨β₂, h₂, e₂⟩
        refine ⟨β₁ + β₂, fun r c hrc => by rw [Matrix.add_apply, h₁ r c hrc, h₂ r c hrc,
          add_zero], ?_⟩
        simp only [Prod.fst_add, Prod.snd_add, map_add, e₁, e₂, Matrix.add_mul, Matrix.mul_add]
        abel
      zero_mem' := ⟨0, fun r c _ => rfl, by simp⟩
      smul_mem' := by
        rintro t s ⟨β₁, h₁, e₁⟩
        refine ⟨t • β₁, fun r c hrc => by rw [Matrix.smul_apply, h₁ r c hrc, smul_zero], ?_⟩
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, e₁, Matrix.smul_mul,
          Matrix.mul_smul, smul_add] }
  refine eq_of_mem_of_finrank_le S (fun ν => ?_) (θ.comp (LinearMap.snd K Ξ Λ)) ?_ hdim
    ⟨β, hβ, e⟩ ⟨β', hβ', e'⟩
  · obtain ⟨ξ, β, hβ, e⟩ := hsurj ν
    exact ⟨ξ, β, hβ, e⟩
  · rintro ⟨ξ₀, ν₀⟩ ⟨β₀, hβ₀, e₀⟩ (h1 : ξ₀ = 0) (h2 : θ ν₀ = 0)
    subst h1
    rw [map_zero] at e₀
    rw [hfib ν₀ β₀ hβ₀ e₀.symm h2]
    rfl

end Counting
