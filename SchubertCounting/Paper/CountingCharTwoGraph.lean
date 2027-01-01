module

public import SchubertCounting.Paper.CountingCharTwoGauss
public import SchubertCounting.Paper.CountingLatticeDetBound

/-!
# Cramer's rule for the scalar graph

Writing the anchors as separate indeterminates gives one polynomial numerator
per row and a common anchor determinant. Their weighted rational values are
the scalar graph values used in the transfer proof.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

section Cramer

variable {F R e j : Type*} [Field F] [CommRing R] [Fintype j] [DecidableEq j]

/-- Evaluating the row numerator and anchor determinant computes the target
obtained by solving the anchor equations. -/
theorem scalar_graph_cramer (φ : R →+* F) (A : Matrix e j R) (J : j → e) (t : j → R) :
    let B := A.submatrix J id
    let C := (A.map φ).submatrix J id
    ((A.map φ * C⁻¹) *ᵥ (φ ∘ t)) = fun i => φ (((A * B.adjugate) *ᵥ t) i) / φ B.det := by
  dsimp only
  let B := A.submatrix J id
  let C := (A.map φ).submatrix J id
  have hD : C.det = φ B.det := (RingHom.map_det φ B).symm
  have hAdj : C.adjugate = B.adjugate.map φ := (RingHom.map_adjugate φ B).symm
  change ((A.map φ * C⁻¹) *ᵥ (φ ∘ t)) = fun i =>
    φ (((A * B.adjugate) *ᵥ t) i) / φ B.det
  rw [Matrix.inv_def, Ring.inverse_eq_inv, hD, Matrix.mul_smul, smul_mulVec, hAdj,
    ← Matrix.map_mul]
  funext i
  change (φ B.det)⁻¹ * (((A * B.adjugate).map φ *ᵥ (φ ∘ t)) i) = _
  rw [← RingHom.map_mulVec, div_eq_mul_inv, mul_comm]

end Cramer

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))

/-- The Deodhar parameters together with the separate anchor variables. -/
abbrev ScalarGraphVar := Fin (numParams a a' z) ⊕ AllowedPos z

/-- The incidence matrix lifted to the variables of the scalar graph. -/
noncomputable def scalarGraphInc :
    Matrix (LowerPos n) (AllowedPos z) (MvPolynomial (ScalarGraphVar a a' z) ℤ) :=
  (formalMatZ a a' z).map (rename Sum.inl).toRingHom

/-- The row numerator of the scalar graph with all anchors left separate. -/
noncomputable def scalarGraphNum (e : LowerPos n) :
    MvPolynomial (ScalarGraphVar a a' z) ℤ :=
  (((scalarGraphInc a a' z) * ((scalarGraphInc a a' z).submatrix
    (anchorRows z L) id).adjugate) *ᵥ fun f => X (Sum.inr f)) e

/-- The anchor determinant lifted to the variables of the scalar graph. -/
noncomputable def scalarGraphDen : MvPolynomial (ScalarGraphVar a a' z) ℤ :=
  ((scalarGraphInc a a' z).submatrix (anchorRows z L) id).det

/-- Lifting the determinant to include anchor variables is just renaming. -/
theorem scalarGraphDen_eq_rename :
    scalarGraphDen a a' z L = rename Sum.inl (anchorDetZ a a' z L) := by
  let ρ : MvPolynomial (Fin (numParams a a' z)) ℤ →+*
      MvPolynomial (ScalarGraphVar a a' z) ℤ := (rename Sum.inl).toRingHom
  let A := (formalMatZ a a' z).submatrix (anchorRows z L) id
  change (ρ.mapMatrix A).det = ρ A.det
  exact (ρ.map_det A).symm

/-- The rational field valuation of a row equals the difference of its two
finite p-adic minima. -/
theorem val0_scalarGraph_cramer (p : ℕ) [Fact p.Prime] (w : (ScalarGraphVar a a' z →₀ ℕ) →+ ℝ)
    {h : ℝ} (hh : 0 ≤ h) (e : LowerPos n) (hn : scalarGraphNum a a' z L e ≠ 0)
    (hd : scalarGraphDen a a' z L ≠ 0) :
    let φ : MvPolynomial (ScalarGraphVar a a' z) ℤ →+*
        FractionRing (MvPolynomial (ScalarGraphVar a a' z) ℚ) :=
      (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom ℚ))
    let M := (scalarGraphInc a a' z).map φ
    let A := M.submatrix (anchorRows z L) id
    let t := fun f : AllowedPos z => φ (X (Sum.inr f))
    val0 (weightedGaussFrac (scaledPadicVal p h hh) w) (((M * A⁻¹) *ᵥ t) e) =
      integralPadicMin p w hn h - integralPadicMin p w hd h := by
  let φ : MvPolynomial (ScalarGraphVar a a' z) ℤ →+*
      FractionRing (MvPolynomial (ScalarGraphVar a a' z) ℚ) :=
    (algebraMap _ _).comp (MvPolynomial.map (Int.castRingHom ℚ))
  let M := (scalarGraphInc a a' z).map φ
  let A := M.submatrix (anchorRows z L) id
  let t := fun f : AllowedPos z => φ (X (Sum.inr f))
  change val0 (weightedGaussFrac (scaledPadicVal p h hh) w) (((M * A⁻¹) *ᵥ t) e) = _
  have hc := congrFun (scalar_graph_cramer φ (scalarGraphInc a a' z)
    (anchorRows z L) (fun f => X (Sum.inr f))) e
  change ((M * A⁻¹) *ᵥ t) e = _ at hc
  rw [hc]
  exact val0_integralGaussFrac_div p w hn hd hh

end Counting
