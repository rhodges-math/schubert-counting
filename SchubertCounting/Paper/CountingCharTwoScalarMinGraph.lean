module

public import SchubertCounting.Paper.CountingCharTwoGraph
public import SchubertCounting.Paper.CountingGaussTransferIdentityTensorTest
public import SchubertCounting.Paper.CountingGaussTransferTensor
public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution

/-! # Minima of the scalar graph and its Cramer fractions -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial Finset GaussSeries

variable {F : Type*} [Field F] {n : ℕ}
variable (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

local notation "σ" => ScalarGraphVar a a' z
local notation "RF" => FractionRing (MvPolynomial (ScalarGraphVar a a' z) F)

/-- Put the integral graph in the rational function field over the chosen
field of constants. -/
noncomputable def scalarIntegralGraphMap : MvPolynomial σ ℤ →+* RF :=
  (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom F))

/-- The scalar test by the minimum of its anchored entries agrees with the
test using the Cramer fractions of the whole target row. -/
theorem scalarMinGraphTest_iff_cramer (ν₀ : AddValuation F (WithTop ℝ))
    (W : Fin (numParams a a' z) → ℝ) (T : AllowedPos z → ℝ) (ω : LowerPos n → ℝ) :
    let ν := weightedGaussFrac ν₀ (gaussCosts (Sum.elim W T))
    let φ := scalarIntegralGraphMap (F := F) a a' z
    ScalarMinGraphTest ν ((scalarGraphInc a a' z).map φ) (anchorRows z L) T ω ↔
      φ (scalarGraphDen a a' z L) ≠ 0 ∧
      ∀ e, ν (φ (scalarGraphNum a a' z L e) / φ (scalarGraphDen a a' z L)) = ↑(ω e) := by
  classical
  let c := gaussCosts (Sum.elim W T)
  let ν := weightedGaussFrac ν₀ c
  let η : MvPolynomial σ F →+* RF := algebraMap _ _
  let φ := scalarIntegralGraphMap (F := F) a a' z
  let M := (scalarGraphInc a a' z).map φ
  let S := M.submatrix (anchorRows z L) id
  let R := cramerNumZ a a' z L
  let D := (scalarGraphDen a a' z L).map (Int.castRingHom F)
  have hD : S.det = φ (scalarGraphDen a a' z L) :=
    (φ.map_det ((scalarGraphInc a a' z).submatrix (anchorRows z L) id)).symm
  have hUnit : IsUnit S ↔ φ (scalarGraphDen a a' z L) ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, hD, isUnit_iff_ne_zero]
  have hCramer (e : LowerPos n) (j : AllowedPos z) :
      (M * S⁻¹) e j = η (rename Sum.inl ((R e j).map (Int.castRingHom F))) / η D := by
    let χ : MvPolynomial σ ℤ →+* RF := φ
    let q (i : AllowedPos z) : MvPolynomial σ ℤ := if i = j then 1 else 0
    have he := congrFun (scalar_graph_cramer χ (scalarGraphInc a a' z) (anchorRows z L) q) e
    have hq (i : AllowedPos z) : χ (q i) = if i = j then 1 else 0 := by
      by_cases hi : i = j <;> simp [q, hi]
    have hh : ((scalarGraphInc a a' z) * ((scalarGraphInc a a' z).submatrix
        (anchorRows z L) id).adjugate) e j = rename Sum.inl (R e j) := by
      let ρ : MvPolynomial (Fin (numParams a a' z)) ℤ →+* MvPolynomial σ ℤ :=
        (rename Sum.inl).toRingHom
      let H := (formalMatZ a a' z).submatrix (anchorRows z L) id
      change ((formalMatZ a a' z).map ρ * (H.map ρ).adjugate) e j = _
      have ha : (H.map ρ).adjugate = H.adjugate.map ρ := (ρ.map_adjugate H).symm
      rw [ha, ← Matrix.map_mul]
      rfl
    change ((M * S⁻¹) *ᵥ (χ ∘ q)) e =
      χ ((((scalarGraphInc a a' z) * ((scalarGraphInc a a' z).submatrix
        (anchorRows z L) id).adjugate) *ᵥ q) e) / χ (scalarGraphDen a a' z L) at he
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hq, q, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hh] at he
    change (M * S⁻¹) e j = η ((rename Sum.inl (R e j)).map (Int.castRingHom F)) / η D at he
    rwa [map_rename] at he
  have hVal (e : LowerPos n) :
      univ.inf (fun j => ν ((M * S⁻¹) e j) + ↑(T j)) =
        ν (φ (scalarGraphNum a a' z L e) / φ (scalarGraphDen a a' z L)) := by
    let value (j : AllowedPos z) := (M * S⁻¹) e j * η (X (Sum.inr j))
    have hT (j : AllowedPos z) : ν (η (X (Sum.inr j))) = ↑(T j) := by
      change weightedGaussFrac ν₀ (gaussCosts (Sum.elim W T)) (algebraMap _ RF (X (Sum.inr j))) = _
      rw [weightedGaussFrac_algebraMap, ← weightedGaussVal_apply, weightedGaussVal_X]
      rfl
    have hterm (j : AllowedPos z) : ν (value j) = ν ((M * S⁻¹) e j) + ↑(T j) := by
      change ν ((M * S⁻¹) e j * η (X (Sum.inr j))) = _
      rw [ν.map_mul, hT]
    have hsum : (∑ j, value j) = φ (scalarGraphNum a a' z L e) / φ (scalarGraphDen a a' z L) := by
      have he := congrFun (scalar_graph_cramer φ (scalarGraphInc a a' z)
        (anchorRows z L) (fun j => X (Sum.inr j))) e
      change ((M * S⁻¹) *ᵥ (fun j => φ (X (Sum.inr j)))) e =
        φ (scalarGraphNum a a' z L e) / φ (scalarGraphDen a a' z L) at he
      have hX (j : AllowedPos z) : φ (X (Sum.inr j)) = η (X (Sum.inr j)) := by
        change η ((X (Sum.inr j)).map (Int.castRingHom F)) = _
        rw [map_X]
      simpa only [Matrix.mulVec, dotProduct, value, hX] using he
    rw [← hsum]
    simp only [← hterm]
    apply le_antisymm
    · exact ν.map_le_sum fun j hj => Finset.inf_le hj
    · refine Finset.le_inf fun j _ => ?_
      simp only [value, hCramer]
      exact weightedGaussFrac_anchored_sum_le_term ν₀ c
        (fun j => (R e j).map (Int.castRingHom F)) D j
  constructor
  · rintro ⟨B, hB, h⟩
    have hinv : S⁻¹ = (↑B⁻¹ : Matrix (AllowedPos z) (AllowedPos z) RF) :=
      Matrix.inv_eq_right_inv (by
        have hS : (B : Matrix (AllowedPos z) (AllowedPos z) RF) = S := hB
        rw [← hS]
        exact B.mul_inv)
    exact ⟨hUnit.mp ⟨B, hB⟩, fun e => (hVal e).symm.trans (by rw [hinv]; exact h e)⟩
  · rintro ⟨hD, h⟩
    obtain ⟨B, hB⟩ := hUnit.mpr hD
    have hinv : S⁻¹ = (↑B⁻¹ : Matrix (AllowedPos z) (AllowedPos z) RF) :=
      Matrix.inv_eq_right_inv (by
        have hS : (B : Matrix (AllowedPos z) (AllowedPos z) RF) = S := hB
        rw [← hS]
        exact B.mul_inv)
    exact ⟨B, hB, fun e => by simpa only [hinv] using (hVal e).trans (h e)⟩

end Counting
