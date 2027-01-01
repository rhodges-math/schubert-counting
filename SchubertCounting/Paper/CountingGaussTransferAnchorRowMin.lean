module

public import SchubertCounting.Paper.CountingGaussTransferIdentityTensor

/-!
# Exact Gauss minimum after a constant anchor basis change

Independent anchor variables record the least coefficient value. An
invertible basis change with both matrices nonnegative for the valuation
preserves that least value.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial

variable {F σ τ a j : Type*} [Field F] [Fintype σ] [Fintype τ] [Fintype a] [Fintype j]
    [DecidableEq j]

local notation "PF" s => (MvPolynomial s F)
local notation "RF" s => (FractionRing (MvPolynomial s F))

/-- Least value of a graph row with independent anchor coordinates,
after applying a constant change of basis. -/
theorem value_anchored_transformed_row_eq_inf (ν₀ : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (f : σ → τ) (g : a × j → τ)
    (hfg : Function.Injective (Sum.elim f g)) (hf : Function.Injective f)
    (G : a → j → RF σ) (t : a → RF σ) (Q : (Matrix j j (RF σ))ˣ)
    (β : a → ℝ)
    (ht : ∀ l, weightedGaussFrac ν₀ w (renameFraction f hf (t l)) = ↑(β l))
    (hQ : ∀ i k, 0 ≤ weightedGaussFrac ν₀ w (renameFraction f hf ((Q : Matrix j j (RF σ)) i k)))
    (hQi : ∀ i k, 0 ≤ weightedGaussFrac ν₀ w (renameFraction f hf ((↑Q⁻¹ : Matrix j j (RF σ)) i k)))
    (hU : ∀ q, weightedGaussFrac ν₀ w (algebraMap (PF τ) (RF τ) (X (g q))) = 0) :
    let ν := weightedGaussFrac ν₀ w
    let e := renameFraction (F := F) f hf
    ν (∑ p : a × j, e (t p.1 * (G p.1 ᵥ* (Q : Matrix j j (RF σ))) p.2) *
      algebraMap (PF τ) (RF τ) (X (g p))) =
        Finset.univ.inf fun p : a × j => ν (e (G p.1 p.2)) + ↑(β p.1) := by
  let ν := weightedGaussFrac ν₀ w
  let e : (RF σ) →+* (RF τ) := renameFraction f hf
  let U (p : a × j) := algebraMap (PF τ) (RF τ) (X (g p))
  let C (p : a × j) := t p.1 * (G p.1 ᵥ* (Q : Matrix j j (RF σ))) p.2
  let X (l : a) (k : j) := t l * G l k
  let Y (l : a) := X l ᵥ* (Q : Matrix j j (RF σ))
  have hXY (l : a) : Y l ᵥ* (↑Q⁻¹ : Matrix j j (RF σ)) = X l := by
    rw [show Y l = X l ᵥ* (Q : Matrix j j (RF σ)) from rfl,
      vecMul_vecMul, Units.mul_inv, vecMul_one]
  have hC (p : a × j) : Y p.1 p.2 = C p := by
    change (((t p.1 • G p.1) ᵥ* (Q : Matrix j j (RF σ))) p.2) = _
    rw [Matrix.smul_vecMul]
    rfl
  have hValue (p : a × j) : ν (e (X p.1 p.2)) = ν (e (G p.1 p.2)) + ↑(β p.1) := by
    change ν (e (t p.1 * G p.1 p.2)) = _
    rw [map_mul, ν.map_mul, ht, add_comm]
  have hrow (v : a → j → RF σ) (M : Matrix j j (RF σ))
      (hM : ∀ i k, 0 ≤ ν (e (M i k))) (M₀ : WithTop ℝ)
      (hv : ∀ p : a × j, M₀ ≤ ν (e (v p.1 p.2))) (q : a × j) :
      M₀ ≤ ν (e ((v q.1 ᵥ* M) q.2)) := by
    rw [Matrix.vecMul, dotProduct, map_sum]
    apply ν.map_le_sum
    intro l _
    rw [map_mul, ν.map_mul]
    exact (add_zero M₀).symm.trans_le (add_le_add (hv (q.1, l)) (hM l q.2))
  have hmin : (Finset.univ.inf fun p : a × j => ν (e (Y p.1 p.2))) =
      Finset.univ.inf fun p : a × j => ν (e (X p.1 p.2)) := by
    apply le_antisymm <;> rw [Finset.le_inf_iff] <;> intro p _
    · have h := hrow Y (↑Q⁻¹ : Matrix j j (RF σ)) hQi _
        (fun q => Finset.inf_le (f := fun x : a × j => ν (e (Y x.1 x.2))) (Finset.mem_univ q)) p
      rwa [hXY] at h
    · exact hrow X (Q : Matrix j j (RF σ)) hQ _
        (fun q => Finset.inf_le (f := fun x : a × j => ν (e (X x.1 x.2))) (Finset.mem_univ q)) p
  change ν (∑ p, e (C p) * U p) = _
  have hfGauss := weightedGaussFrac_independent_sum_eq_inf ν₀ w f g hfg hf C
  change ν (∑ p, e (C p) * U p) = Finset.univ.inf (fun p => ν (e (C p) * U p)) at hfGauss
  have hU' (p : a × j) : ν (U p) = 0 := hU p
  simp only [ν.map_mul, hU', add_zero, ← hC] at hfGauss
  simp only [← hC]
  rw [hfGauss, hmin]
  exact Finset.inf_congr rfl fun p _ => hValue p

end Counting.GaussSeries
