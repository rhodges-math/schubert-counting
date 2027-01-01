module

public import SchubertCounting.Paper.CountingCharTwoRealRows
public import SchubertCounting.Paper.CountingCharTwoGeometry
public import SchubertCounting.Paper.CountingLabelCostSpan

/-! # Equivalence of the scalar test and the real Cramer criterion -/

@[expose] public section

namespace Counting

open MvPolynomial Finset Set GaussSeries BruhatIntervals.TypeA

variable {n b : ℕ}

section ScalarTest

variable (a a' z : Equiv.Perm (Fin n)) (p : ℕ) [Fact p.Prime]
variable (δ : ℝ) (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z))

local notation "W" => realPriority δ b ∘ L.values ω
local notation "U" => realPriority δ b ∘ ω
local notation "T" => U ∘ anchorRows z L
local notation "cost" => gaussCosts (Sum.elim W T)

/-- At zero coefficient cost the scalar test is exactly the real Cramer
criterion. The polynomial inputs are the integral incidence polynomials. -/
theorem scalarGraphTestAtZero_iff_realConsistent (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ ω) (hδ : Transcendental ℚ δ) :
    scalarGraphTestAtZero a a' z L p cost U ↔ RealLabelConsistent a a' z δ ω L := by
  classical
  rw [realLabelConsistent_iff_rowCosts a a' z δ ω L hL hω hδ]
  let D := realLabelPolyValue δ (L.values ω) (anchorDet a a' z L)
  let R := scalarRealRowCost a a' z δ ω L
  have hD : scalarGraphDen a a' z L ≠ 0 ↔ anchorDet a a' z L ≠ 0 := by
    rw [scalarGraphDen_eq_rename, anchorDet_eq_map]
    exact (map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).trans
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).symm
  have hDen (hd : scalarGraphDen a a' z L ≠ 0) :
      integralPadicMin p cost hd 0 = D := by
    apply WithTop.coe_inj.mp
    rw [← weightedGauss_integralPadicMin p _ hd le_rfl, weightedGauss_scalarGraphDen_at_zero]
    exact weightedGauss_eq_realLabelPolyValue a a' z δ (L.values ω) (hD.mp hd)
  have hNum (e : LowerPos n) (hn : scalarGraphNum a a' z L e ≠ 0) :
      (↑(integralPadicMin p cost hn 0) : WithTop ℝ) = univ.inf (R e) := by
    rw [← weightedGauss_integralPadicMin p _ hn le_rfl, weightedGauss_scalarGraphNum_at_zero]
    rfl
  constructor
  · rintro ⟨hn, hd, htest⟩
    refine ⟨hD.mp hd, fun e => ?_⟩
    rw [← hNum e (hn e), WithTop.coe_inj]
    have he := congrFun htest e
    change integralPadicMin p cost (hn e) 0 - integralPadicMin p cost hd 0 = U e at he
    rw [hDen hd] at he
    exact (sub_eq_iff_eq_add).mp he
  · rintro ⟨hd, hrows⟩
    have hd' := hD.mpr hd
    have hn (e : LowerPos n) : scalarGraphNum a a' z L e ≠ 0 := by
      intro hz
      have he := weightedGauss_scalarGraphNum_at_zero a a' z p δ ω L e
      change weightedGauss (scaledPadicVal p 0 le_rfl) cost
        ((scalarGraphNum a a' z L e).map (Int.castRingHom ℚ)) = univ.inf (R e) at he
      rw [hz, map_zero, weightedGauss_zero, hrows e] at he
      cases he
    refine ⟨hn, hd', ?_⟩
    funext e
    have he := WithTop.coe_inj.mp ((hNum e (hn e)).trans (hrows e))
    change integralPadicMin p cost (hn e) 0 - integralPadicMin p cost hd' 0 = U e
    rw [hDen hd']
    exact (sub_eq_iff_eq_add).mpr he

end ScalarTest

/-- The scalar test over any prime field agrees with the characteristic zero label
criterion once the priority preserves the finite lexicographic comparisons. -/
theorem primeGraphTest_iff_consistent
    (p : ℕ) [Fact p.Prime]
    (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (ha' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v))
    (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (hL : L.IsLabel (Fin.revPerm * w)) (hω : LinearIndependent ℚ ω) (hδ : Transcendental ℚ δ)
    (hm : IsStrictMongeValue (realPriority δ b ∘ ω))
    (hpriority : RealLabelConsistent (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) δ ω L ↔
      IsConsistent (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω L) :
    reducedGraphTest p (gaussCosts (Sum.elim (realPriority δ b ∘ L.values ω)
      ((realPriority δ b ∘ ω) ∘ anchorRows (Fin.revPerm * w) L)))
      (scalarGraphNum (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) L)
      (scalarGraphDen (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) L)
      (realPriority δ b ∘ ω) ↔
    IsConsistent (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω L := by
  classical
  let a := Fin.revPerm * u
  let a' := Fin.revPerm * v
  let z := Fin.revPerm * w
  let W := realPriority δ b ∘ L.values ω
  let U := realPriority δ b ∘ ω
  let T := U ∘ anchorRows z L
  let c := gaussCosts (Sum.elim W T)
  have hi : LinearIndependent ℚ U :=
    hω.map' (realPriority δ b) (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have hc : Module.finrank ℚ (Submodule.span ℚ
      (range fun j : ScalarGraphVar a a' z => c (Finsupp.single j 1))) =
        Fintype.card (LowerPos n) := by
    have he : (fun j : ScalarGraphVar a a' z => c (Finsupp.single j 1)) = Sum.elim W T := by
      funext j
      simp [c, gaussCosts_single]
    rw [he]
    exact (label_realCostSpan hL ω hω hδ).2.2
  exact (scalarGraph_reduced_iff_zero u v w hbal ha ha' L p c hc U hm hi).trans
    ((scalarGraphTestAtZero_iff_realConsistent a a' z p δ ω L hL hω hδ).trans hpriority)

end Counting
