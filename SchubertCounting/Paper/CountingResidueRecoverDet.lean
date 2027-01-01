module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import SchubertCounting.Paper.CountingResidueRecoverUnique

/-! # Recovered anchor differences force a full-rank exponent matrix -/

@[expose] public section

namespace Counting

open Matrix

variable {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ]
variable {n d : ℕ}

/-- The nonanchor-to-anchor differences of an independent family are independent. -/
theorem independent_anchor_differences (L : Label n d) (hc : Fintype.card L.NonAnchor = d)
    (hAnc : ∀ e, L.anchor (L.anchor e) = L.anchor e)
    (ω : LowerPos n → Γ) (hω : LinearIndependent ℚ ω) :
    LinearIndependent ℚ (fun k => ω (L.nonAnchorAt hc k) - ω (L.anchor (L.nonAnchorAt hc k))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  let c (p : LowerPos n) : ℚ := ∑ k, u k *
    ((if L.nonAnchorAt hc k = p then 1 else 0) - if L.anchor (L.nonAnchorAt hc k) = p then 1 else 0)
  have hSum : ∑ p, c p • ω p = 0 := by
    rw [← hu]
    simp only [c, Finset.sum_smul, mul_sub, sub_smul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun p k => if L.anchor _ = p then _ else _)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_sub, Finset.sum_sub_distrib]
  have hc0 := Fintype.linearIndependent_iff.mp hω c hSum
  intro k
  have h := hc0 (L.nonAnchorAt hc k)
  simp only [c] at h
  rw [Finset.sum_eq_single k] at h
  · simpa [L.anchor_nonAnchorAt_ne hc k] using h
  · intro j _ hj
    have h1 : L.nonAnchorAt hc j ≠ L.nonAnchorAt hc k :=
      fun e => hj (L.nonAnchorAt_injective hc e)
    have h2 : L.anchor (L.nonAnchorAt hc j) ≠ L.nonAnchorAt hc k :=
      fun e => L.anchor_nonAnchorAt_ne hc k (by rw [← e, hAnc])
    simp [h1, h2]
  · simp

/-- Exponent rows realizing all independent nonanchor differences form a matrix
of nonzero determinant. -/
theorem exponentMatrix_det_ne_of_carries (L : Label n d) (hc : Fintype.card L.NonAnchor = d)
    (hAnc : ∀ e, L.anchor (L.anchor e) = L.anchor e)
    (ω : LowerPos n → Γ) (hω : LinearIndependent ℚ ω) (W : Fin d → Γ)
    (hCarry : LabelCarriesValues L ω W) : L.exponentMatrix.det ≠ 0 := by
  let D (i : Fin d) := ω (L.nonAnchorAt hc i) - ω (L.anchor (L.nonAnchorAt hc i))
  have hD : LinearIndependent ℤ D := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr
    (independent_anchor_differences L hc hAnc ω hω)
  have hE (i : Fin d) : D i = ∑ j, L.exponentMatrix i j • W j := by
    have h :
      L.exponentMatrix = (fun k j => L.row (L.nonAnchorAt hc k) j : Matrix (Fin d) (Fin d) ℤ) :=
      dite_eq_left hc
    rw [h]
    exact hCarry _
  intro h
  obtain ⟨u, hn, hu⟩ := L.exponentMatrix.exists_vecMul_eq_zero_iff.mpr h
  have hSum : ∑ i, u i • D i = 0 := by
    simp only [hE, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    change ∑ j, ((u ᵥ* L.exponentMatrix) j) • W j = 0
    rw [hu]
    simp
  exact hn (funext fun i => Fintype.linearIndependent_iff.mp hD u hSum i)

end Counting
