module

public import SchubertCounting.Paper.CountingCharTwoGraph
public import SchubertCounting.Paper.CountingCharTwoGraphTranslate
public import SchubertCounting.Paper.CountingGaussTransferAnchor
public import SchubertCounting.Paper.CountingPerturbBoundCompare
public import SchubertCounting.Paper.CountingSpanRealLabels

/-! # Scalar Cramer values with separate anchor variables -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial Finset GaussSeries

/-- At zero coefficient cost, moving the integral polynomial to the rationals
or to the complex numbers gives the same weighted support. -/
theorem weightedGauss_at_zero_int_cast {σ : Type*} (p : ℕ) [Fact p.Prime]
    (c : (σ →₀ ℕ) →+ ℝ) (f : MvPolynomial σ ℤ) :
    weightedGauss (scaledPadicVal p 0 le_rfl) c (f.map (Int.castRingHom ℚ)) =
      weightedGauss (genericCoefficientValue ℝ) c (f.map (Int.castRingHom ℂ)) := by
  rw [weightedGauss, weightedGauss, support_map_of_injective _ Int.cast_injective,
    support_map_of_injective _ Int.cast_injective]
  refine Finset.inf_congr rfl fun m hm => ?_
  have hQ : (f.coeff m : ℚ) ≠ 0 := by exact_mod_cast (mem_support_iff.mp hm)
  have hC : (f.coeff m : ℂ) ≠ 0 := by exact_mod_cast (mem_support_iff.mp hm)
  rw [weightedTerm, weightedTerm, coeff_map, coeff_map]
  change scaledPadicVal p 0 le_rfl (f.coeff m : ℚ) + ↑(c m) =
    genericCoefficientValue ℝ (f.coeff m : ℂ) + ↑(c m)
  rw [scaledPadicVal_apply p hQ, genericCoefficientValue_ne_zero hC, zero_mul, WithTop.coe_zero]

variable {n b : ℕ} (a a' z : Equiv.Perm (Fin n))
local notation "Q" => Fin (numParams a a' z)

private theorem scalarGraphNum_eq_sum (L : Label n (numParams a a' z)) (e : LowerPos n) :
    scalarGraphNum a a' z L e =
      ∑ j : AllowedPos z, rename Sum.inl (cramerNumZ a a' z L e j) * X (Sum.inr j) := by
  let ρ : MvPolynomial Q ℤ →+* MvPolynomial (ScalarGraphVar a a' z) ℤ := (rename Sum.inl).toRingHom
  let M := formalMatZ a a' z
  let S := M.submatrix (anchorRows z L) id
  change (((M.map ρ) * (S.map ρ).adjugate) *ᵥ fun j => X (Sum.inr j)) e = _
  have ha : (S.map ρ).adjugate = S.adjugate.map ρ := (ρ.map_adjugate S).symm
  rw [ha, ← Matrix.map_mul]
  rfl

/-- The scalar anchor value ignores the independent variables at the anchors. -/
theorem weightedGauss_scalarGraphDen_at_zero (p : ℕ) [Fact p.Prime] (δ : ℝ)
    (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z)) :
    let W := realPriority δ b ∘ L.values ω
    let T := (realPriority δ b ∘ ω) ∘ anchorRows z L
    weightedGauss (scaledPadicVal p 0 le_rfl) (gaussCosts (Sum.elim W T))
      ((scalarGraphDen a a' z L).map (Int.castRingHom ℚ)) =
        weightedGauss (genericCoefficientValue ℝ) (gaussCosts W) (anchorDet a a' z L) := by
  dsimp only
  rw [scalarGraphDen_eq_rename, map_rename, weightedGauss_rename_injective _ _ Sum.inl_injective,
    gaussCosts_comp_mapDomain_real]
  change weightedGauss (scaledPadicVal p 0 le_rfl) (gaussCosts (realPriority δ b ∘ L.values ω))
    ((anchorDetZ a a' z L).map (Int.castRingHom ℚ)) = _
  rw [weightedGauss_at_zero_int_cast, ← anchorDet_eq_map]

/-- The numerator value is the least of the Cramer polynomial values plus
their respective anchor costs. The independent anchors prevent cancellation. -/
theorem weightedGauss_scalarGraphNum_at_zero (p : ℕ) [Fact p.Prime] (δ : ℝ)
    (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z)) (e : LowerPos n) :
    let W := realPriority δ b ∘ L.values ω
    let T := (realPriority δ b ∘ ω) ∘ anchorRows z L
    weightedGauss (scaledPadicVal p 0 le_rfl) (gaussCosts (Sum.elim W T))
      ((scalarGraphNum a a' z L e).map (Int.castRingHom ℚ)) =
        univ.inf (fun j => weightedGauss (genericCoefficientValue ℝ) (gaussCosts W)
          (cramerNum a a' z L e j) + ↑(T j)) := by
  classical
  let W := realPriority δ b ∘ L.values ω
  let T := (realPriority δ b ∘ ω) ∘ anchorRows z L
  let c := gaussCosts (Sum.elim W T)
  let ν := scaledPadicVal p 0 le_rfl
  let f (j : AllowedPos z) := (cramerNumZ a a' z L e j).map (Int.castRingHom ℚ)
  have hN : (scalarGraphNum a a' z L e).map (Int.castRingHom ℚ) = anchoredNumerator f := by
    rw [scalarGraphNum_eq_sum, map_sum]
    simp only [anchoredNumerator, map_mul, map_rename, map_X, f]
  change weightedGauss ν c ((scalarGraphNum a a' z L e).map (Int.castRingHom ℚ)) = _
  rw [hN, weightedGauss_anchoredNumerator]
  refine Finset.inf_congr rfl fun j _ => ?_
  rw [← weightedGaussVal_apply, AddValuation.map_mul, weightedGaussVal_apply,
    show c = gaussCosts (Sum.elim W T) from rfl, weightedGaussVal_X,
    weightedGauss_rename_injective _ _ Sum.inl_injective, gaussCosts_comp_mapDomain_real]
  change weightedGauss ν (gaussCosts W) (f j) + ↑(T j) =
    weightedGauss (genericCoefficientValue ℝ) (gaussCosts W) (cramerNum a a' z L e j) + ↑(T j)
  change weightedGauss (scaledPadicVal p 0 le_rfl) (gaussCosts W)
    ((cramerNumZ a a' z L e j).map (Int.castRingHom ℚ)) + ↑(T j) = _
  have he : cramerNum a a' z L e j = (cramerNumZ a a' z L e j).map (Int.castRingHom ℂ) :=
    congrFun (congrFun (cramerNum_eq_map a a' z L) e) j
  rw [weightedGauss_at_zero_int_cast, he]

end Counting
