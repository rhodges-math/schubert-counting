module

public import SchubertCounting.Paper.CountingGaussTransferTail
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.List.Indexes

/-!
# Scaled p-adic costs and reduction of polynomial support

At cost zero the coefficient valuation on the rationals is trivial. Scaling
the p-adic valuation by a nonnegative cost gives each integral coefficient a
nonnegative slope. Precisely the slope-zero terms survive modulo p.
-/

@[expose] public section

namespace Counting

open MvPolynomial GaussCostTerm

variable (p : ℕ) [Fact p.Prime]

/-- The scaled `p`-adic value `h · v_p`, with value `⊤` at zero, satisfies the ultrametric
inequality. -/
theorem padic_scaled_add (h : ℝ) (hh : 0 ≤ h) (x y : ℚ) :
    min (if x = 0 then ⊤ else (↑(h * (padicValRat p x : ℝ)) : WithTop ℝ))
      (if y = 0 then ⊤ else ↑(h * (padicValRat p y : ℝ))) ≤
        if x + y = 0 then ⊤ else ↑(h * (padicValRat p (x + y) : ℝ)) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x + y = 0
  · simp [hxy]
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
  have hmin := padicValRat.min_le_padicValRat_add (p := p) hxy
  rcases le_total (padicValRat p x) (padicValRat p y) with hc | hc
  · rw [min_eq_left hc] at hmin
    exact (min_le_left _ _).trans (WithTop.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin) hh))
  · rw [min_eq_right hc] at hmin
    exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hmin) hh))

/-- The coefficient valuation on the rationals given by the scaled p-adic order. -/
noncomputable def scaledPadicVal (h : ℝ) (hh : 0 ≤ h) : AddValuation ℚ (WithTop ℝ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else ↑(h * (padicValRat p x : ℝ)))
    (ite_eq_left rfl) (by simp) (padic_scaled_add p h hh) (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy), padicValRat.mul hx hy]
      simp [Int.cast_add, mul_add, WithTop.coe_add])

/-- The value of a nonzero rational coefficient is the scaled p-adic order. -/
theorem scaledPadicVal_apply {h : ℝ} {hh : 0 ≤ h} {x : ℚ} (hx : x ≠ 0) :
    scaledPadicVal p h hh x = (↑(h * (padicValRat p x : ℝ)) : WithTop ℝ) := by
  simp [scaledPadicVal, hx]

variable {σ : Type*}

/-- The affine value of an integral term under variation of the p-adic cost. -/
noncomputable def padicCostTerm (ω : (σ →₀ ℕ) →+ ℝ) (f : MvPolynomial σ ℤ)
    (m : σ →₀ ℕ) : GaussCostTerm :=
  ⟨ω m, padicValInt p (f.coeff m)⟩

/-- Reduction of an integral polynomial to the prime field. -/
noncomputable def primeReduce (f : MvPolynomial σ ℤ) : MvPolynomial σ (ZMod p) :=
  f.map (Int.castRingHom (ZMod p))

/-- A supported term has slope zero exactly when it survives reduction. -/
theorem padicCostTerm_zero_iff {ω : (σ →₀ ℕ) →+ ℝ} {f : MvPolynomial σ ℤ}
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    (padicCostTerm p ω f m).slope = 0 ↔ m ∈ (primeReduce p f).support := by
  have hn := mem_support_iff.mp hm
  have hp : p ≠ 1 := (Fact.out : Nat.Prime p).ne_one
  simp [padicCostTerm, primeReduce, mem_support_iff, coeff_map, padicValInt.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd, hp, hn]

/-- The minimum of the varying p-adic costs over the nonzero integral terms. -/
noncomputable def integralPadicMin (ω : (σ →₀ ℕ) →+ ℝ) {f : MvPolynomial σ ℤ}
    (hf : f ≠ 0) (h : ℝ) : ℝ :=
  let _ : Nonempty (f.support : Type _) := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hf)
  minValue (fun m : f.support => padicCostTerm p ω f m.1) h

/-- A polynomial with a bounded p-adic minimum has a surviving term modulo p. -/
theorem primeReduce_ne_zero_of_bound {ω : (σ →₀ ℕ) →+ ℝ} {f : MvPolynomial σ ℤ} (hf : f ≠ 0)
    (B : ℝ) (hB : ∀ h : ℝ, 0 ≤ h → integralPadicMin p ω hf h ≤ B) :
    primeReduce p f ≠ 0 := by
  let _ : Nonempty (f.support : Type _) := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hf)
  obtain ⟨m, hm⟩ := exists_zero_slope_of_bounded
    (fun m : f.support => padicCostTerm p ω f m.1) (fun _ => Nat.cast_nonneg _) B hB
  exact support_nonempty.mp ⟨m, (padicCostTerm_zero_iff p m.2).mp hm⟩

/-- At large p-adic costs the weighted value is the least weight of a term of the reduction. -/
theorem integralPadicMin_eventually_reduce {ω : (σ →₀ ℕ) →+ ℝ} {f : MvPolynomial σ ℤ}
    (hf : f ≠ 0) (hr : primeReduce p f ≠ 0) :
    ∃ H : ℝ, ∀ h ≥ H, integralPadicMin p ω hf h =
      (primeReduce p f).support.inf' (support_nonempty.mpr hr) ω := by
  classical
  let _ : Nonempty (f.support : Type _) := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hf)
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hr) ω
  have hm' : m ∈ f.support := support_map_subset _ _ hm
  let k : f.support := ⟨m, hm'⟩
  have hk : (padicCostTerm p ω f k).slope = 0 :=
    (padicCostTerm_zero_iff p (ω := ω) hm').mpr hm
  have hbest (i : f.support) (hi : (padicCostTerm p ω f i).slope = 0) :
      (padicCostTerm p ω f k).intercept ≤ (padicCostTerm p ω f i).intercept := by
    change ω m ≤ ω i.1
    rw [← he]
    exact Finset.inf'_le ω ((padicCostTerm_zero_iff p i.2).mp hi)
  obtain ⟨H, hH⟩ := minValue_eventually_eq_intercept
    (fun m : f.support => padicCostTerm p ω f m.1) (k := k) hk
    (fun _ => Nat.cast_nonneg _) hbest
  exact ⟨H, fun h hh => (hH h hh).trans he.symm⟩

end Counting
