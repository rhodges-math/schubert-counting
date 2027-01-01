module

public import SchubertCounting.Paper.CountingTriangleLatticeGaussianCovariance
public import SchubertCounting.Paper.CountingTriangleLatticePivots

/-! # Pivot valuations as splines on the permutohedral graph

Remark 4.48 attaches to `A ∈ GL_n(D)` and `π ∈ S_n` the linear form
`ρ_A(π) = ∑_r d_π(A)_r t_r`. A linear form `∑_r c_r t_r` with coefficients in `V` is recorded
here by its coefficient vector `c`. The permutation `σ` acts by `σ(t_r) = t_{σ(r)}`, so on
coefficient vectors by `c ↦ c ∘ σ⁻¹`, and the dot action is
`(σ · ρ)(π) = σ(ρ(σ⁻¹ π))`. The form `x (t_i - t_j)` has coefficient vector
`x e_i - x e_j`. This file proves `ρ_{P_σ A} = σ · ρ_A` and the two displayed formulas for the
increments of an exchange, in the form `(s_ij · ρ_A)(π) - ρ_A(π) = ξ (t_i - t_j)` and
`ρ_A(π) - ρ_A(π') = η (t_i - t_j)`.
-/

@[expose] public section

namespace Counting

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ
local notation "S" => Equiv.Perm (Fin (m + 1))

/-- The pivot spline `π ↦ ρ_A(π) = ∑_r d_π(A)_r t_r` of Remark 4.48, as coefficient vectors. -/
noncomputable def pivotSpline (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U) :
    S → Fin (m + 1) → V :=
  fun π => divisionRingOrderedPivotValues ν ψ A π

/-- The dot action `(σ · ρ)(π) = σ(ρ(σ⁻¹ π))` of Remark 4.48, with `σ(t_r) = t_{σ(r)}`. -/
def splineDot (σ : S) (ρ : S → Fin (m + 1) → V) : S → Fin (m + 1) → V :=
  fun π r => ρ (σ⁻¹ * π) (σ⁻¹ r)

/-- The coefficient vector of the linear form `x (t_i - t_j)`. -/
def rootMultiple (i j : Fin (m + 1)) (x : V) : Fin (m + 1) → V :=
  Pi.single i x - Pi.single j x

/-- **Remark 4.48.** Permuting rows acts on pivot splines by the dot action:
`ρ_{P_σ A} = σ · ρ_A`. -/
theorem pivotSpline_perm_mul (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U) (σ : S) :
    pivotSpline ν ψ (permMatrixUnit D (m + 1) σ * A) = splineDot σ (pivotSpline ν ψ A) := by
  funext π r
  have h := divisionRingOrderedPivotValues_perm_left ν ψ A σ⁻¹ π
  rw [map_inv, inv_inv] at h
  exact congrFun h r

/-- **Remark 4.48.** Across an exchange `π → π'` with increments `ξ, η` in the positions
`i, j`, `ρ_A(π) - ρ_A(π') = η (t_i - t_j)`. In particular `ρ_A` is a degree-one spline. -/
theorem pivotSpline_sub_eq_eta (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U)
    {π π' : S} {ξ η : V}
    (e : PivotExchange (pivotSpline ν ψ A π) (pivotSpline ν ψ A π') ξ η) :
    pivotSpline ν ψ A π - pivotSpline ν ψ A π' = rootMultiple e.left e.right η := by
  funext r
  simp only [Pi.sub_apply, rootMultiple]
  by_cases hl : r = e.left
  · subst r
    rw [e.left_eta, Pi.single_eq_same, Pi.single_eq_of_ne e.distinct]
    abel
  by_cases hr : r = e.right
  · subst r
    rw [e.right_eta, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm e.distinct)]
    abel
  rw [e.fixed r hl hr, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hr]
  abel

/-- **Remark 4.48.** For the exchange `π → π' = π s_k` with `i = π(k)` and `j = π(k + 1)`
in the positions `i, j` with increments `ξ, η`,
`(s_ij · ρ_A)(π) - ρ_A(π) = ξ (t_i - t_j)`. -/
theorem splineDot_swap_sub_eq_xi (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V) (A : U)
    (π : S) (k : Fin m) {ξ η : V}
    (e : PivotExchange (pivotSpline ν ψ A π)
      (pivotSpline ν ψ A (π * adjSwap (n := m + 1) k)) ξ η)
    (hl : e.left = π (letterLeft (n := m + 1) k)) (hr : e.right = π (letterRight (n := m + 1) k)) :
    splineDot (Equiv.swap e.left e.right) (pivotSpline ν ψ A) π - pivotSpline ν ψ A π =
      rootMultiple e.left e.right ξ := by
  have hπ : Equiv.swap e.left e.right * π = π * adjSwap (n := m + 1) k := by
    rw [hl, hr, Equiv.swap_apply_apply, adjSwap, mul_assoc, inv_mul_cancel, mul_one]
  funext r
  simp only [splineDot, Pi.sub_apply, rootMultiple, Equiv.swap_inv, hπ]
  by_cases hrl : r = e.left
  · subst r
    rw [Equiv.swap_apply_left, e.right_xi, Pi.single_eq_same, Pi.single_eq_of_ne e.distinct]
    abel
  by_cases hrr : r = e.right
  · subst r
    rw [Equiv.swap_apply_right, e.left_xi, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm e.distinct)]
    abel
  rw [Equiv.swap_apply_of_ne_of_ne hrl hrr, e.fixed r hrl hrr, Pi.single_eq_of_ne hrl,
    Pi.single_eq_of_ne hrr]
  abel

end Counting
