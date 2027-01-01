module

public import SchubertCounting.Paper.CountingCharTwoScalarBound
public import SchubertCounting.Paper.CountingCharTwoScalarTest
public import SchubertCounting.Paper.CountingIncidenceOperator

/-!
# Scalar reduction modulo a prime for the incidence graph

The anchor matrix restricted to the source support has a polynomial inverse.
Using it with the separate anchor variables supplies the determinant bound
in the scalar transfer. Only the flag-geometry span implication is needed
along the path of real p-adic coefficient costs.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial Set
open BruhatIntervals.TypeA

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (lbl : Label n (numParams a a' z))
variable (p : ℕ) [Fact p.Prime] (w : (ScalarGraphVar a a' z →₀ ℕ) →+ ℝ)

/-- The scalar rational incidence test at zero coefficient cost. -/
def scalarGraphTestAtZero (ω : LowerPos n → ℝ) : Prop :=
  ∃ (hn : ∀ e, scalarGraphNum a a' z lbl e ≠ 0) (hd : scalarGraphDen a a' z lbl ≠ 0),
    padicGraphValues p w hn hd 0 = ω

private theorem formalMatZ_has_support_inverse
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') :
    ∃ Bi : Matrix (AllowedPos z) (AllowedPos z) (MvPolynomial (Fin (numParams a a' z)) ℤ),
      Bi * (formalMatZ a a' z).submatrix (fun e : AllowedPos z => e.val) id = 1 := by
  let q : Fin (numParams a a' z) → MvPolynomial (Fin (numParams a a' z)) ℤ := X
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  let S := shearX a z x
  let T := Incidence.columnCoeffs a' z y
  refine ⟨Incidence.supportInverse (z := z) S T, ?_⟩
  change Incidence.supportInverse S T * (paramMatrix a a' z q).submatrix
    (fun e : AllowedPos z => e.val) id = 1
  rw [← Incidence.operator_eq_paramMatrix]
  exact Incidence.supportInverse_mul_square (isLowerUni_shearX ha x)
    (Incidence.columnCoeffs_lowerUni ha' y)

/-- Prime reduction preserves the scalar graph test under the flag-geometry
span implication along the coefficient-cost path. -/
theorem scalarGraph_reduced_iff_zero_of_span
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card (LowerPos n)) (hw : ∀ m, w m ∈ L)
    {U : Set (LowerPos n → ℝ)} (hU : IsOpen U) {ω : LowerPos n → ℝ}
    (hω : ω ∈ U) (hind : LinearIndependent ℚ ω)
    (hspan : ∀ (hn : ∀ e, scalarGraphNum a a' z lbl e ≠ 0)
      (hd : scalarGraphDen a a' z lbl ≠ 0) (h : ℝ), 0 ≤ h → h ∉ L →
      padicGraphValues p w hn hd h ∈ U → LinearIndependent ℚ (padicGraphValues p w hn hd h) →
      L ≤ Submodule.span ℚ (range (padicGraphValues p w hn hd h))) :
    reducedGraphTest p w (scalarGraphNum a a' z lbl) (scalarGraphDen a a' z lbl) ω ↔
      scalarGraphTestAtZero a a' z lbl p w ω := by
  classical
  obtain ⟨Bi, hBi⟩ := formalMatZ_has_support_inverse a a' z ha ha'
  obtain ⟨B, hB⟩ := scalar_anchor_det_uniform p w (formalMatZ a a' z)
    Subtype.val (anchorRows z lbl) Bi hBi ω
  have transfer (hn : ∀ e, scalarGraphNum a a' z lbl e ≠ 0)
      (hd : scalarGraphDen a a' z lbl ≠ 0) :
      reducedGraphTest p w (scalarGraphNum a a' z lbl) (scalarGraphDen a a' z lbl) ω ↔
        padicGraphValues p w hn hd 0 = ω := by
    refine reducedGraphTest_iff_at_zero p w hn hd hcard hw hU hω hind (hspan hn hd) B ?_
    intro h hh hv
    let φ : MvPolynomial (ScalarGraphVar a a' z) ℤ →+*
        FractionRing (MvPolynomial (ScalarGraphVar a a' z) ℚ) :=
      (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom ℚ))
    let M := (scalarGraphInc a a' z).map φ
    let S := M.submatrix (anchorRows z lbl) id
    let t := fun j : AllowedPos z => φ (X (Sum.inr j))
    let ν := weightedGaussFrac (scaledPadicVal p h hh) w
    have hφ : Function.Injective φ := by
      change Function.Injective
        ((algebraMap (MvPolynomial (ScalarGraphVar a a' z) ℚ)
          (FractionRing (MvPolynomial (ScalarGraphVar a a' z) ℚ))) ∘
          (MvPolynomial.map (Int.castRingHom ℚ)))
      exact (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ Int.cast_injective)
    have hDet : S.det = φ (scalarGraphDen a a' z lbl) :=
      (φ.map_det ((scalarGraphInc a a' z).submatrix (anchorRows z lbl) id)).symm
    have hφd := (map_ne_zero_iff φ hφ).mpr hd
    have hS : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr (hDet.symm ▸ hφd))
    have hx (e : LowerPos n) : ((M * S⁻¹) *ᵥ t) e ≠ 0 := by
      have he := congrFun (scalar_graph_cramer φ (scalarGraphInc a a' z)
        (anchorRows z lbl) (fun j => X (Sum.inr j))) e
      change ((M * S⁻¹) *ᵥ t) e = φ (scalarGraphNum a a' z lbl e) /
        φ (scalarGraphDen a a' z lbl) at he
      rw [he]
      exact div_ne_zero ((map_ne_zero_iff φ hφ).mpr (hn e)) hφd
    have htgt (e : LowerPos n) : (ω e : WithTop ℝ) ≤ ν (((M * S⁻¹) *ᵥ t) e) := by
      have he := val0_scalarGraph_cramer a a' z lbl p w hh e (hn e) hd
      change val0 ν (((M * S⁻¹) *ᵥ t) e) = padicGraphValues p w hn hd h e at he
      rw [← coe_val0 ν (hx e), he, hv]
    have hbound := hB h hh hS htgt
    change val0 ν S.det ≤ B at hbound
    rw [hDet] at hbound
    change val0 ν (integralGaussFrac (scalarGraphDen a a' z lbl)) ≤ B at hbound
    rwa [val0_integralGaussFrac p w hd hh] at hbound
  constructor
  · intro hred
    have hcopy := hred
    obtain ⟨hd', hn', _⟩ := hcopy
    have hd : scalarGraphDen a a' z lbl ≠ 0 := fun h => hd' (by simp [primeReduce, h])
    have hn (e) : scalarGraphNum a a' z lbl e ≠ 0 := fun h => hn' e (by simp [primeReduce, h])
    exact ⟨hn, hd, (transfer hn hd).mp hred⟩
  · rintro ⟨hn, hd, hv⟩
    exact (transfer hn hd).mpr hv

end Counting
