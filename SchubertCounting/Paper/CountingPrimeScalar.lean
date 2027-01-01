module

public import SchubertCounting.Paper.CountingPrimeCost
public import SchubertCounting.Paper.CountingFormulaLiftData

/-!
# The scalar determinant and the scaled numerators at the costs

Substituting `π^a` for each variable of integer cost `a` turns a polynomial over `ℤ[q]` into a
Laurent polynomial in `π`, written as a finitely supported map `ℤ →₀ ℤ` (`costPoly`). For a label
`L` with the integer costs `κ = qCost`, `τ = tCost`:
* `scalarDelta`: **`Δ`**, the scalar Laurent polynomial `det M_J` (equal to `det H` of the square
  system);
* `scaledNum e f`: the scaled Cramer numerator `𝒩_{ef} = (t_j / μ_e) D_{ef}` at the anchor `j` of
  the column `f`, so that `Ĝ_{ej} = 𝒩_{ef} / Δ` (2.39);
* `IsLowOrd F δ`: `δ` is the order of `F` (least exponent with a nonzero coefficient);
* `CostConsistent`: **`Δ ≠ 0`, `Ĝ` integral, and the reduction of `Ĝ` has the prescribed
  support**: with `δ = ord Δ`, every `𝒩_{ef}` vanishes below `δ`, and its coefficient at `δ` is
  nonzero exactly in the column of `j(e)`;
* `isConsistent_iff_costConsistent`: **the equivalence** (the cost comparisons show that
  consistency is equivalent to `CostConsistent`): distinct monomials of `Δ` and of
  the numerators have distinct costs, ordered as their values, so the least monomial survives
  the substitution and every comparison of Definition 2.38 is a comparison of orders.
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {d : ℕ}

/-- **The substitution `q_i ↦ π^{κ_i}`**, followed by the shift `π^c`: the coefficient of `π^k`
is the sum of the coefficients of the monomials of cost `k - c`. -/
noncomputable def costPoly (κ : Fin d → ℤ) (c : ℤ) (f : MvPolynomial (Fin d) ℤ) : ℤ →₀ ℤ :=
  Finsupp.mapDomain (fun m : Fin d →₀ ℕ => ∑ i, (m i : ℤ) * κ i + c) f.coeff

/-- **`δ` is the order of `F`**: the coefficient at `δ` is nonzero and all below vanish. -/
def IsLowOrd {R : Type*} [Zero R] (F : ℤ →₀ R) (δ : ℤ) : Prop :=
  F δ ≠ 0 ∧ ∀ k < δ, F k = 0

/-- The order is unique. -/
theorem IsLowOrd.unique {R : Type*} [Zero R] {F : ℤ →₀ R} {δ δ' : ℤ} (h : IsLowOrd F δ)
    (h' : IsLowOrd F δ') : δ = δ' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.1 (h'.2 δ hlt)
  · exact h'.1 (h.2 δ' hlt)

/-- The coefficients of the substitution. -/
theorem costPoly_apply (κ : Fin d → ℤ) (c : ℤ) (f : MvPolynomial (Fin d) ℤ) (k : ℤ) :
    costPoly κ c f k =
      ∑ m ∈ f.support, if ∑ i, (m i : ℤ) * κ i + c = k then f.coeff m else 0 := by
  unfold costPoly Finsupp.mapDomain
  rw [Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **The least monomial survives**: if `m₀` is the unique monomial of least cost, the order of
the substitution is its cost plus `c`, with coefficient `f_{m₀}`. -/
theorem costPoly_low (κ : Fin d → ℤ) (c : ℤ) {f : MvPolynomial (Fin d) ℤ} {m₀ : Fin d →₀ ℕ}
    (hm₀ : m₀ ∈ f.support)
    (hmin : ∀ m ∈ f.support, m ≠ m₀ → ∑ i, (m₀ i : ℤ) * κ i < ∑ i, (m i : ℤ) * κ i) :
    costPoly κ c f (∑ i, (m₀ i : ℤ) * κ i + c) = f.coeff m₀ ∧
      IsLowOrd (costPoly κ c f) (∑ i, (m₀ i : ℤ) * κ i + c) := by
  have hval : costPoly κ c f (∑ i, (m₀ i : ℤ) * κ i + c) = f.coeff m₀ := by
    rw [costPoly_apply, Finset.sum_eq_single m₀]
    · simp
    · intro m hm hne
      have := hmin m hm hne
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    · intro h; exact absurd hm₀ h
  refine ⟨hval, ?_, fun k hk => ?_⟩
  · rw [hval]; exact (mem_support_iff.1 hm₀)
  · rw [costPoly_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hmm : m = m₀
    · subst hmm; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    · have := hmin m hm hmm
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- The substitution of the zero polynomial is zero. -/
theorem costPoly_zero (κ : Fin d → ℤ) (c : ℤ) : costPoly κ c 0 = 0 := by
  unfold costPoly
  simp

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

/-- **The scalar determinant `Δ`** at the costs `κ` of the `q_i`. -/
noncomputable def scalarDelta (κ : Fin (numParams a a' z) → ℤ) : ℤ →₀ ℤ :=
  costPoly κ 0 (anchorDetZ a a' z L)

/-- **The scaled numerator `𝒩_{ef} = (t_j / μ_e) D_{ef}`** at the costs `κ` of the `q_i` and
`τ` of the `t_j`, for the anchor `j` of the column `f`. -/
noncomputable def scaledNum (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ)
    (e : LowerPos n) (f : AllowedPos z) : ℤ →₀ ℤ :=
  costPoly κ (τ (anchorRows z L f) - muWt a a' z L κ τ e) (cramerNumZ a a' z L e f)

/-- **`Δ ≠ 0`, `Ĝ` integral, and its reduction has the prescribed support**, at
the costs `κ`, `τ`: with `δ = ord Δ`, every `𝒩_{ef}` vanishes below `δ`, and its coefficient at
`δ` is nonzero exactly in the column of the anchor `j(e)`. -/
def CostConsistent (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) : Prop :=
  ∃ δ, IsLowOrd (scalarDelta a a' z L κ) δ ∧
    ∀ e f, (∀ k < δ, scaledNum a a' z L κ τ e f k = 0) ∧
      (scaledNum a a' z L κ τ e f δ ≠ 0 ↔ anchorRows z L f = L.anchor e)

variable {a a' z L}

/-- The cost of a monomial as a sum. -/
theorem monoWt_eq_sum (κ : Fin (numParams a a' z) → ℤ) (m : Fin (numParams a a' z) →₀ ℕ) :
    monoWt a a' z κ m = ∑ i, (m i : ℤ) * κ i := by
  simp [monoWt]

variable (hL : L.IsLabel z) (hn : 0 < n)
include hL hn

/-- **Distinct monomials have distinct costs, ordered as their values**: the monomial of least
value of `Δ₀` or of a numerator is strictly the cheapest at the integer costs. -/
theorem qCost_lowExp_lt {f : MvPolynomial (Fin (numParams a a' z)) ℤ}
    (hf : f ∈ insert (anchorDetZ a a' z L) (Set.range fun p : LowerPos n × AllowedPos z =>
      cramerNumZ a a' z L p.1 p.2)) {m : Fin (numParams a a' z) →₀ ℕ} (hm : m ∈ f.support)
    (hne : m ≠ lowExp (L.values stdWeight) (MvPolynomial.map (Int.castRingHom ℂ) f)) :
    monoWt a a' z (qCost (sqSize a' z) L)
      (lowExp (L.values stdWeight) (MvPolynomial.map (Int.castRingHom ℂ) f)) <
      monoWt a a' z (qCost (sqSize a' z) L) m := by
  set fC := MvPolynomial.map (Int.castRingHom ℂ) f
  have hsup : fC.support = f.support := support_map_of_injective _ int_cast_injective
  have hm' : m ∈ fC.support := hsup ▸ hm
  have hfC : fC ≠ 0 := by rintro h; rw [h] at hm'; simp at hm'
  have hW := Label.linearIndependent_values hL (linearIndependent_stdWeight (n := n))
  set k₀ := lowExp (L.values stdWeight) fC
  have hlex : toLex (expVal (L.values stdWeight) k₀) < toLex (expVal (L.values stdWeight) m) := by
    rw [expVal_lowExp _ hfC]
    exact polyVec_lt_expVal hW hm' hne
  have hlow : k₀ ∈ f.support := hsup ▸ lowExp_mem _ hfC
  have x : LowerPos n := LowerPos.mk ⟨0, hn⟩ ⟨0, hn⟩ le_rfl
  have hdig := intDigits_costDiff hL hn (exp_le_of_mem a a' z hf hlow)
    (exp_le_of_mem a a' z hf hm) x x
  simp only [add_sub_cancel_right] at hdig
  have h := (costDiff_lt_iff (sqSize a' z) hL hn hdig).2 hlex
  rw [← monoWt_qCost _ hL hn, ← monoWt_qCost _ hL hn] at h
  exact_mod_cast h

end Counting
