module

public import SchubertCounting.Paper.CountingPerturbOrderedSeparate
public import SchubertCounting.Paper.CountingPerturbOrderedThm

/-! # The charts under ring maps and the conjugating substitution

The conjugating substitution is linear in the variations with constant coefficients.

* `chartVarX_map`, `chartVarYi_map`: a ring map of power series that sends constants to constants
  through a field map `φ` carries the varied charts at `q` to the varied charts at `φ q`, with the
  mapped variations;
* `conjSubst B Bi`: the linear substitution `ξ ↦ ξ`, `η_k ↦ B η_k B⁻¹` of the chart variables
  (`B`, `Bi` constant matrices), `hasSubst_conjSubst`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

section Map

variable {K K' : Type*} [Field K] [Field K'] {σ τ : Type*} {ℓ h d : ℕ}
  (φ : K →+* K') (Ψ : MvPowerSeries σ K →+* MvPowerSeries τ K')

/-- The first parameter list commutes with applying `φ` to the parameters. -/
theorem xPart_comp (dx : ℕ) (q : Fin d → K) : xPart dx (φ ∘ q) = φ ∘ xPart dx q := by
  funext j; simp only [xPart, Function.comp_apply]; split_ifs <;> simp

/-- The second parameter list commutes with applying `φ` to the parameters. -/
theorem yPart_comp (dx : ℕ) (q : Fin d → K) : yPart dx (φ ∘ q) = φ ∘ yPart dx q := by
  funext j; simp only [yPart, Function.comp_apply]; split_ifs <;> simp

variable (hΨ : ∀ c, Ψ (C c) = C (φ c))
include hΨ

/-- A ring map of series that sends constants through `φ` carries `c (1 + ξ)` to `φ(c) (1 + Ψ ξ)`.
-/
theorem map_varBlock {m : ℕ} (c : K) (ξ : Matrix (Fin m) (Fin m) (MvPowerSeries σ K)) :
    ((C c : MvPowerSeries σ K) • (1 + ξ)).map Ψ =
      (C (φ c) : MvPowerSeries τ K') • (1 + ξ.map Ψ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, hΨ,
    map_add, Matrix.one_apply]
  split_ifs <;> simp

/-- **The left chart under a ring map**: `X(x(I + ξ))` goes to `X(φx(I + Ψξ))`. -/
theorem chartVarX_map (q : Fin d → K) (ξ : ℕ → Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries σ K)) :
    (chartVarX a z q ξ).map (fun M => M.map Ψ) =
      chartVarX a z (φ ∘ q) (fun k => (ξ k).map Ψ) := by
  have h1 := shearList_map (RingHom.mapMatrix Ψ) 1 (insertionWord a) (scanChoices a z)
    (fun k => (C (xPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + ξ k))
  refine h1.trans ?_
  show shearList 1 (insertionWord a) (scanChoices a z) _ =
    shearList 1 (insertionWord a) (scanChoices a z) _
  congr 1
  funext k
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, xPart_comp φ]
  exact map_varBlock φ Ψ hΨ _ _

/-- **The inverse right chart under a ring map**: `Y(y(I + η))⁻¹` goes to
`Y(φy(I + Ψη))⁻¹`. -/
theorem chartVarYi_map (q : Fin d → K) (η : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    (chartVarYi a a' z q η).map (fun M => M.map Ψ) =
      chartVarYi a a' z (φ ∘ q) (fun k => (η k).map Ψ) := by
  have h1 := shearListInv_map (RingHom.mapMatrix Ψ) 1 (insertionWord a') (scanChoices a' z)
    (fun k => (C (yPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + η k))
  refine h1.trans ?_
  show shearListInv 1 (insertionWord a') (scanChoices a' z) _ =
    shearListInv 1 (insertionWord a') (scanChoices a' z) _
  congr 1
  funext k
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, yPart_comp φ]
  exact map_varBlock φ Ψ hΨ _ _

end Map

section Subst

variable {K : Type*} [Field K] {ℓ h : ℕ}

variable (a a' z) in
/-- **The conjugating substitution** of the chart variables: `ξ ↦ ξ` and
`(η_k)_{ij} ↦ (B η_k B⁻¹)_{ij} = ∑_{i',j'} B_{ii'} (η_k)_{i'j'} B⁻¹_{j'j}`, for constant `B`, `Bi`.
-/
noncomputable def conjSubst (B Bi : Matrix (Fin h) (Fin h) K) :
    ChartVar a a' z ℓ h → MvPowerSeries (ChartVar a a' z ℓ h) K
  | Sum.inl v => X (Sum.inl v)
  | Sum.inr (k, i, j) => ∑ i', ∑ j', C (B i i' * Bi j' j) * X (Sum.inr (k, i', j'))

/-- The conjugating substitution has no constant terms. -/
theorem conjSubst_ordGe (B Bi : Matrix (Fin h) (Fin h) K) (s : ChartVar a a' z ℓ h) :
    OrdGe 1 (conjSubst a a' z (ℓ := ℓ) B Bi s) := by
  rw [ordGe_one_iff]
  rcases s with v | ⟨k, i, j⟩
  · simp [conjSubst]
  · simp [conjSubst]

/-- The conjugating substitution can be substituted into power series. -/
theorem hasSubst_conjSubst (B Bi : Matrix (Fin h) (Fin h) K) :
    HasSubst (conjSubst a a' z (ℓ := ℓ) B Bi) :=
  hasSubst_of_constantCoeff_zero fun s => ordGe_one_iff.mp (conjSubst_ordGe B Bi s)

/-- Substituting into zero gives zero. -/
theorem subst_conj_zero (B Bi : Matrix (Fin h) (Fin h) K) :
    subst (R := K) (conjSubst a a' z (ℓ := ℓ) B Bi) (0 : MvPowerSeries _ K) = 0 := by
  rw [← coe_substAlgHom (hasSubst_conjSubst B Bi), map_zero]

end Subst

section Int

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] {v : AddValuation K Γ₀}
  {σ τ : Type*}

end Int

end Counting
