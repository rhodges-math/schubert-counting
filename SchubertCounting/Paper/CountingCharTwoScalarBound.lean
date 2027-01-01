module

public import SchubertCounting.Paper.CountingCharTwoGraph
public import SchubertCounting.Paper.CountingGaussTransferBounds
public import SchubertCounting.Paper.CountingGaussTransferTensor

/-!
# The scalar anchor inverse bound

The source-support inverse has integral polynomial entries. Those entries
are uniformly bounded below as the coefficient cost increases. Separate
anchors recover a lower bound for each graph entry. The inverse identity
on the support then bounds the scalar anchor determinant above.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial GaussCostTerm Set

section IntegralPolynomial

variable {σ : Type*} [Fintype σ] (p : ℕ) [Fact p.Prime] (w : (σ →₀ ℕ) →+ ℝ)

/-- The value of any one integral polynomial has a lower bound uniform in
the nonnegative p-adic coefficient cost. -/
theorem integralGaussFrac_uniform_lower (f : MvPolynomial σ ℤ) :
    ∃ b : ℝ, ∀ h : ℝ, ∀ hh : 0 ≤ h, (b : WithTop ℝ) ≤
      weightedGaussFrac (scaledPadicVal p h hh) w (integralGaussFrac f) := by
  by_cases hf : f = 0
  · refine ⟨0, fun h hh => ?_⟩
    simp [hf, integralGaussFrac]
  refine ⟨integralPadicMin p w hf 0, fun h hh => ?_⟩
  rw [integralGaussFrac, weightedGaussFrac_algebraMap, weightedGauss_integralPadicMin p w hf hh,
    WithTop.coe_le_coe]
  let _ : Nonempty (f.support : Type _) := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hf)
  let t := fun m : f.support => padicCostTerm p w f m.1
  change minValue t 0 ≤ minValue t h
  apply (le_minValue_iff t).mpr
  intro m
  have hm := minValue_le t 0 m
  have hs : (0 : ℚ) ≤ (t m).slope := Nat.cast_nonneg _
  rw [GaussCostTerm.eval, smul_zero, zero_add] at hm
  exact hm.trans (le_add_of_nonneg_left (smul_nonneg hs hh))

/-- The same uniform lower bound can be chosen for a finite family. -/
theorem integralGaussFrac_family_lower {ι : Type*} [Finite ι] (f : ι → MvPolynomial σ ℤ) :
    ∃ b : ℝ, ∀ h : ℝ, ∀ hh : 0 ≤ h, ∀ i, (b : WithTop ℝ) ≤
      weightedGaussFrac (scaledPadicVal p h hh) w (integralGaussFrac (f i)) := by
  choose c hc using fun i => integralGaussFrac_uniform_lower p w (f i)
  obtain ⟨b, hb⟩ := (finite_range c).bddBelow
  exact ⟨b, fun h hh i => (WithTop.coe_le_coe.mpr (hb (mem_range_self i))).trans (hc i h hh)⟩

end IntegralPolynomial

section Graph

variable {σ i e : Type*} [Fintype σ] [Fintype i] [DecidableEq i] [Fintype e]

/-- Integral polynomials in the variables `σ ⊕ i`. -/
abbrev PolyZ (σ i : Type*) := MvPolynomial (σ ⊕ i) ℤ
/-- Rational polynomials in the variables `σ ⊕ i`. -/
abbrev PolyQ (σ i : Type*) := MvPolynomial (σ ⊕ i) ℚ
/-- The rational function field in the variables `σ ⊕ i`. -/
abbrev GraphFrac (σ i : Type*) := FractionRing (PolyQ σ i)

/-- Integral polynomials in `σ ⊕ i` as rational functions. -/
noncomputable def graphFracHom : PolyZ σ i →+* GraphFrac σ i :=
  (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom ℚ))

/-- An integral polynomial inverse on the support bounds the anchor determinant
whenever the weighted target covers its prescribed values. -/
theorem scalar_anchor_det_uniform (p : ℕ) [Fact p.Prime] (w : ((σ ⊕ i) →₀ ℕ) →+ ℝ)
    (A : Matrix e i (MvPolynomial σ ℤ)) (I J : i → e)
    (Bi : Matrix i i (MvPolynomial σ ℤ)) (hBi : Bi * A.submatrix I id = 1)
    (ω : e → ℝ) :
    ∃ B : ℝ, ∀ h : ℝ, ∀ hh : 0 ≤ h,
      let φ : PolyZ σ i →+* GraphFrac σ i := graphFracHom
      let M := (A.map (rename Sum.inl).toRingHom).map φ
      let S := M.submatrix J id
      let t := fun j : i => φ (X (Sum.inr j))
      let ν := weightedGaussFrac (scaledPadicVal p h hh) w
      IsUnit S → (∀ k, (ω k : WithTop ℝ) ≤ ν (((M * S⁻¹) *ᵥ t) k)) →
      val0 ν S.det ≤ B := by
  classical
  let ρ : MvPolynomial σ ℤ →+* PolyZ σ i := (rename Sum.inl).toRingHom
  let φ : PolyZ σ i →+* GraphFrac σ i := graphFracHom
  let β := φ.comp ρ
  let η := algebraMap (PolyQ σ i) (GraphFrac σ i)
  let H := A.submatrix J id
  let R := A * H.adjugate
  let d := (ρ H.det).map (Int.castRingHom ℚ)
  let f (k : e) (j : i) := (R k j).map (Int.castRingHom ℚ)
  let M := (A.map ρ).map φ
  let S := M.submatrix J id
  let G := M * S⁻¹
  let t := fun j : i => φ (X (Sum.inr j))
  let B₀ := (Bi.map ρ).map φ
  have hB₀ : B₀ * M.submatrix I id = 1 := by
    change Bi.map β * (A.submatrix I id).map β = 1
    rw [← Matrix.map_mul, hBi, Matrix.map_one β (map_zero _) (map_one _)]
  have hG (k : e) (j : i) : G k j = η (rename Sum.inl (f k j)) / η d := by
    have he : G = (β H.det)⁻¹ • R.map β := by
      change A.map β * (H.map β)⁻¹ = _
      have hD : (H.map β).det = β H.det := (β.map_det H).symm
      have hAdj : (H.map β).adjugate = H.adjugate.map β := (β.map_adjugate H).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv, hD, hAdj, Matrix.mul_smul, ← Matrix.map_mul]
    rw [he, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, Matrix.map_apply, mul_comm]
    change η ((ρ (R k j)).map (Int.castRingHom ℚ)) * (η d)⁻¹ =
      η (rename Sum.inl ((R k j).map (Int.castRingHom ℚ))) * (η d)⁻¹
    rw [show ρ (R k j) = rename Sum.inl (R k j) from rfl, MvPolynomial.map_rename]
  have ht (j : i) : t j = η (X (Sum.inr j)) := by
    change η ((X (Sum.inr j)).map (Int.castRingHom ℚ)) = _
    rw [map_X]
  obtain ⟨a, ha⟩ := integralGaussFrac_family_lower p w
    (fun x : i × i => ρ (Bi x.1 x.2))
  obtain ⟨c, hc⟩ := (finite_range
    (fun x : e × i => ω x.1 - w (Finsupp.single (Sum.inr x.2) 1))).bddBelow
  refine ⟨-(Fintype.card i • (a + c)), fun h hh hS htgt => ?_⟩
  let ν := weightedGaussFrac (scaledPadicVal p h hh) w
  have hνt (j : i) : ν (t j) = ↑(w (Finsupp.single (Sum.inr j) 1)) := by
    rw [ht]
    change weightedGaussFrac (scaledPadicVal p h hh) w
      (algebraMap (PolyQ σ i) (GraphFrac σ i) (X (Sum.inr j))) = _
    rw [weightedGaussFrac_algebraMap, weightedGauss, support_X, Finset.inf_singleton, weightedTerm,
      coeff_X_same, AddValuation.map_one, zero_add]
  have hGbound (k : e) (j : i) : (c : WithTop ℝ) ≤ ν (G k j) := by
    have hle := weightedGaussFrac_anchored_sum_le_term (scaledPadicVal p h hh) w (f k) d j
    change ν (∑ l, (η (rename Sum.inl (f k l)) / η d) * η (X (Sum.inr l))) ≤
      ν ((η (rename Sum.inl (f k j)) / η d) * η (X (Sum.inr j))) at hle
    have hsum : (∑ l, (η (rename Sum.inl (f k l)) / η d) * η (X (Sum.inr l))) =
        (G *ᵥ t) k := by
      simp only [Matrix.mulVec, dotProduct, hG, ht]
    rw [hsum, ← hG, ← ht] at hle
    have hlow : (ω k : WithTop ℝ) ≤ ν (G k j * t j) := (htgt k).trans hle
    by_cases hzero : G k j = 0
    · simp [hzero]
    have hg0 := coe_val0 ν hzero
    rw [ν.map_mul, hνt, ← hg0, ← WithTop.coe_add, WithTop.coe_le_coe] at hlow
    rw [← hg0, WithTop.coe_le_coe]
    exact (hc (mem_range_self (k, j))).trans (by linarith)
  have hSleft : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hlow (j k : i) : ((a + c : ℝ) : WithTop ℝ) ≤ ν (S⁻¹ j k) := by
    rw [WithTop.coe_add]
    exact val_anchor_inverse_lower ν I M B₀ S⁻¹ hB₀ (fun i j => ha h hh (i, j))
      (fun i j => hGbound (I i) j) j k
  exact val0_det_le_of_inverse_lower ν S S⁻¹ hSleft (a + c) hlow

end Graph

end Counting
