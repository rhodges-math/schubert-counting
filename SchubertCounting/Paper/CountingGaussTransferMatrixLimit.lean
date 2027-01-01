module

public import SchubertCounting.Paper.CountingGaussTransferPerturb
public import Mathlib.Order.Filter.Finite

/-!
# Matrix solves along an auxiliary valuation path

An endpoint over the fixed subfield is invertible whenever the varying
inverse is bounded and the matrix error has arbitrarily large value.
An invertible endpoint conversely gives eventual bounds and preserves
the limiting values of the solved target.
-/

@[expose] public section

namespace Counting.GaussSeries

open Matrix Filter Set SkewFields

variable {K E r c : Type*} [Field K] [Field E]

/-- The range of a finite fixed family has a uniform value lower bound. -/
theorem fixed_value_bound {ι : Type*} [Finite ι] (ν : AddValuation K (WithTop ℝ))
    (x : ι → K) : ∃ b : ℝ, ∀ i, (b : WithTop ℝ) ≤ ν (x i) := by
  obtain ⟨b, hb⟩ := (finite_range (fun i => val0 ν (x i))).bddBelow
  refine ⟨b, fun i => ?_⟩
  by_cases h : x i = 0
  · simp [h]
  · rw [← coe_val0 ν h, WithTop.coe_le_coe]
    exact hb (mem_range_self i)

variable [Fintype c] [DecidableEq c]

/-- An invertible fixed endpoint and sufficiently small errors give an
invertible rational square with an eventual inverse bound. -/
theorem unit_of_fixed_limit (f : K →+* E) (ν₀ : AddValuation K (WithTop ℝ))
    (ν : ℝ → AddValuation E (WithTop ℝ)) (hf : ∀ h x, ν h (f x) = ν₀ x)
    (A : Matrix c c E) (W : (Matrix c c K)ˣ)
    (hA : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j,
      (B : WithTop ℝ) ≤ ν h ((A - (↑W : Matrix c c K).map f) i j)) :
    ∃ U : (Matrix c c E)ˣ, (U : Matrix c c E) = A ∧
      ∃ b : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j,
        (b : WithTop ℝ) ≤ ν h ((↑U⁻¹ : Matrix c c E) i j) := by
  let W₁ := Units.map f.mapMatrix.toMonoidHom W
  let A₀ := (↑W : Matrix c c K).map f
  let B₀ := (↑W⁻¹ : Matrix c c K).map f
  have hB₀ : (↑W₁⁻¹ : Matrix c c E) = B₀ := rfl
  have hA₀ : (W₁ : Matrix c c E) = A₀ := rfl
  have hAB : A₀ * B₀ = 1 := by rw [← hA₀, ← hB₀, Units.mul_inv]
  let Err := B₀ * (A - A₀)
  obtain ⟨b, hb⟩ := fixed_value_bound ν₀ (fun p : c × c => (↑W⁻¹ : Matrix c c K) p.1 p.2)
  have hb₀ (h : ℝ) (i j : c) : (b : WithTop ℝ) ≤ ν h (B₀ i j) := by
    change (b : WithTop ℝ) ≤ ν h (f ((↑W⁻¹ : Matrix c c K) i j))
    rw [hf]
    exact hb (i, j)
  have hErr : ∀ᶠ h : ℝ in atTop, ∀ i j, ((1 : ℝ) : WithTop ℝ) ≤ ν h (Err i j) := by
    filter_upwards [hA (1 - b)] with h hsmall
    intro i j
    have he := val_matrix_mul_lower (ν h) B₀ (A - A₀) (hb₀ h) hsmall i j
    rwa [← WithTop.coe_add, show b + (1 - b) = 1 by ring] at he
  obtain ⟨h, he⟩ := hErr.exists
  obtain ⟨U₁, hU₁⟩ := isUnit_one_add_of_val_pos (ν h) Err zero_lt_one he
  have hprod : A₀ * (1 + Err) = A := by
    rw [mul_add, mul_one, show Err = B₀ * (A - A₀) from rfl, ← mul_assoc, hAB, one_mul]
    abel
  refine ⟨W₁ * U₁, by rw [Units.val_mul, hA₀, hU₁, hprod], b, ?_⟩
  filter_upwards [hErr] with t ht
  intro i j
  have hunit := val_inv_one_add_nonneg (ν t) Err zero_lt_one ht U₁ hU₁
  have hv := val_matrix_mul_lower (ν t) (↑U₁⁻¹ : Matrix c c E) B₀ hunit (hb₀ t) i j
  rwa [zero_add, ← hB₀, ← Units.val_mul, ← mul_inv_rev] at hv

/-- A uniformly bounded inverse rules out a fixed kernel at the endpoint. -/
theorem fixed_limit_unit_of_inverse_bound (f : K →+* E) (ν₀ : AddValuation K (WithTop ℝ))
    (ν : ℝ → AddValuation E (WithTop ℝ)) (hf : ∀ h x, ν h (f x) = ν₀ x)
    (U : (Matrix c c E)ˣ) (A₀ : Matrix c c K)
    (hA : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j,
      (B : WithTop ℝ) ≤ ν h (((U : Matrix c c E) - A₀.map f) i j))
    (b : ℝ) (hb : ∀ h : ℝ, 0 ≤ h → ∀ i j, (b : WithTop ℝ) ≤ ν h ((↑U⁻¹ : Matrix c c E) i j)) :
    IsUnit A₀ := by
  rw [isUnit_iff_mulVec_eq_zero]
  intro x hx
  let x₁ := f ∘ x
  let A := (U : Matrix c c E)
  let B := (↑U⁻¹ : Matrix c c E)
  have hzero : (A₀.map f) *ᵥ x₁ = 0 := by
    funext i
    rw [Pi.zero_apply]
    change (A₀.map f *ᵥ (f ∘ x)) i = 0
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero]
  have hdiff : (A - A₀.map f) *ᵥ x₁ = A *ᵥ x₁ := by rw [Matrix.sub_mulVec, hzero, sub_zero]
  obtain ⟨a, ha⟩ := fixed_value_bound ν₀ x
  have hkernel : x₁ = 0 := by
    refine val_mulVec_no_kernel_limit ν (fun _ => A) (fun _ => B) x₁
      (fun _ _ => U.inv_mul) b hb ?_ ?_
    · intro i _
      exact ⟨val0 ν₀ (x i), fun h _ => congrArg (WithTop.untopD 0) (hf h (x i))⟩
    · intro C
      obtain ⟨h, he, hh⟩ := ((hA (C - a)).and (eventually_ge_atTop (0 : ℝ))).exists
      refine ⟨h, hh, fun i => ?_⟩
      have hv := val_mulVec_lower (ν h) (A - A₀.map f) x₁ he
        (fun j => by change (a : WithTop ℝ) ≤ ν h (f (x j)); rw [hf]; exact ha j) i
      rwa [← WithTop.coe_add, sub_add_cancel, hdiff] at hv
  funext i
  apply f.injective
  rw [Pi.zero_apply, map_zero]
  exact congrFun hkernel i

/-- The error of an anchor solve tends in value to infinity. The anchors
remain in the fixed subfield while the incidence entries vary. -/
theorem eventually_fixed_solve_error [Finite r] (f : K →+* E)
    (ν₀ : AddValuation K (WithTop ℝ)) (ν : ℝ → AddValuation E (WithTop ℝ))
    (hf : ∀ h x, ν h (f x) = ν₀ x) (A : Matrix r c E) (A₀ : Matrix r c K)
    (hA : ∀ B : ℝ, ∀ᶠ h : ℝ in atTop, ∀ i j, (B : WithTop ℝ) ≤ ν h ((A - A₀.map f) i j))
    (obs : c → r) (t : c → K) (U : (Matrix c c E)ˣ) (W : (Matrix c c K)ˣ)
    (hU : (U : Matrix c c E) = A.submatrix obs id)
    (hW : (W : Matrix c c K) = A₀.submatrix obs id)
    (b : ℝ) (hb : ∀ᶠ h : ℝ in atTop, ∀ i j, (b : WithTop ℝ) ≤ ν h ((↑U⁻¹ : Matrix c c E) i j))
    (B : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∀ i, (B : WithTop ℝ) ≤ ν h
      (((A * (↑U⁻¹ : Matrix c c E)) *ᵥ (f ∘ t)) i -
        f (((A₀ * (↑W⁻¹ : Matrix c c K)) *ᵥ t) i)) := by
  let J := A.submatrix obs id
  let A₁ := A₀.map f
  let J₁ := A₁.submatrix obs id
  let G₀ := A₀ * (↑W⁻¹ : Matrix c c K)
  let G₁ := G₀.map f
  let t₁ := f ∘ t
  have hG₁ : G₁ * J₁ = A₁ := by
    have hsub : J₁ = (↑W : Matrix c c K).map f := by rw [hW]; rfl
    rw [hsub, show G₁ = (A₀ * (↑W⁻¹ : Matrix c c K)).map f from rfl,
      ← Matrix.map_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hEq :
      ((A - A₁) - G₁ * (J - J₁)) * (↑U⁻¹ : Matrix c c E) =
        A * (↑U⁻¹ : Matrix c c E) - G₁ := by
    calc
      _ = (A - G₁ * J) * (↑U⁻¹ : Matrix c c E) := by
        rw [Matrix.mul_sub, hG₁]
        congr 1
        abel
      _ = _ := by
        have hJ : J = ↑U := hU.symm
        rw [Matrix.sub_mul, Matrix.mul_assoc, hJ, Units.mul_inv, Matrix.mul_one]
  obtain ⟨a, ha⟩ := fixed_value_bound ν₀ (fun p : r × c => G₀ p.1 p.2)
  obtain ⟨d, hd⟩ := fixed_value_bound ν₀ t
  let C := B - d - b
  let L := max C (C - a)
  filter_upwards [hA L, hb] with h hm hu
  have hg₁ (i : r) (j : c) : (a : WithTop ℝ) ≤ ν h (G₁ i j) := by
    change (a : WithTop ℝ) ≤ ν h (f (G₀ i j))
    rw [hf]
    exact ha (i, j)
  have ht₁ (j : c) : (d : WithTop ℝ) ≤ ν h (t₁ j) := by
    change (d : WithTop ℝ) ≤ ν h (f (t j))
    rw [hf]
    exact hd j
  have hsub (i : r) (j : c) : (C : WithTop ℝ) ≤ ν h (((A - A₁) - G₁ * (J - J₁)) i j) := by
    have h₁ : (C : WithTop ℝ) ≤ ν h ((A - A₁) i j) :=
      (WithTop.coe_le_coe.mpr (le_max_left _ _)).trans (hm i j)
    have h₂ := val_matrix_mul_lower (ν h) G₁ (J - J₁) hg₁ (fun i j => hm (obs i) j) i j
    have h₃ : C ≤ a + L := by
      change C ≤ a + max C (C - a)
      linarith [le_max_right C (C - a)]
    exact (le_min h₁ ((WithTop.coe_le_coe.mpr h₃).trans
      (by rwa [WithTop.coe_add]))).trans ((ν h).map_sub _ _)
  have hG := val_matrix_mul_lower (ν h) ((A - A₁) - G₁ * (J - J₁))
    (↑U⁻¹ : Matrix c c E) hsub hu
  simp only [hEq, ← WithTop.coe_add] at hG
  intro i
  have ht := val_mulVec_lower (ν h) (A * (↑U⁻¹ : Matrix c c E) - G₁) t₁ hG ht₁ i
  rw [← WithTop.coe_add, show C + b + d = B by dsimp [C]; ring, Matrix.sub_mulVec] at ht
  change (B : WithTop ℝ) ≤ ν h
    (((A * (↑U⁻¹ : Matrix c c E)) *ᵥ t₁) i - f ((G₀ *ᵥ t) i))
  rw [RingHom.map_mulVec]
  exact ht

end Counting.GaussSeries
