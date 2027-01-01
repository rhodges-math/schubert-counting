module

public import SchubertCounting.Paper.CountingCharTwoScalarMinReduced
public import SchubertCounting.Paper.CountingGaussTransferCyclicScalarTest

/-! # Scalar consistency at the fixed cyclic endpoint -/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial Incidence Finset

variable {F σ τ r i : Type*} [Field F] [Fintype i] [DecidableEq i]

/-- A scalar field embedding that preserves values preserves the minimum of
the anchored coefficients. -/
theorem scalarMinGraphTest_map_valuation
    (ν : AddValuation (FractionRing (MvPolynomial σ F)) (WithTop ℝ))
    (μ : AddValuation (FractionRing (MvPolynomial τ F)) (WithTop ℝ))
    (φ : FractionRing (MvPolynomial σ F) →+* FractionRing (MvPolynomial τ F))
    (hφ : ∀ x, μ (φ x) = ν x)
    (A : Matrix r i (FractionRing (MvPolynomial σ F))) (I : i → r) (T : i → ℝ) (ω : r → ℝ) :
    ScalarMinGraphTest μ (A.map φ) I T ω ↔ ScalarMinGraphTest ν A I T ω := by
  let S := A.submatrix I id
  let φm : Matrix i i (FractionRing (MvPolynomial σ F)) →+*
      Matrix i i (FractionRing (MvPolynomial τ F)) := φ.mapMatrix
  let pack := Units.map φm.toMonoidHom
  have hpack (U : (Matrix i i (FractionRing (MvPolynomial σ F)))ˣ) (hU :
      (U : Matrix i i (FractionRing (MvPolynomial σ F))) = S) :
      ↑(pack U) = (A.map φ).submatrix I id := by
    change (↑U : Matrix i i (FractionRing (MvPolynomial σ F))).map φ = _
    rw [hU]
    rfl
  have ht (U : (Matrix i i (FractionRing (MvPolynomial σ F)))ˣ) (e : r) :
      univ.inf (fun j => μ ((A.map φ * (↑(pack U)⁻¹ : Matrix i i
        (FractionRing (MvPolynomial τ F)))) e j) + ↑(T j)) =
      univ.inf (fun j =>
        ν ((A * (↑U⁻¹ : Matrix i i (FractionRing (MvPolynomial σ F)))) e j) + ↑(T j)) := by
    apply Finset.inf_congr rfl
    intro j _
    change μ ((A.map φ * (↑U⁻¹ : Matrix i i (FractionRing (MvPolynomial σ F))).map φ) e j) +
      ↑(T j) = _
    rw [← Matrix.map_mul, Matrix.map_apply, hφ]
  constructor
  · rintro ⟨B, hB, h⟩
    have hUnit : IsUnit (S.map φ) := ⟨B, hB⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hUnit
    have hdet : (S.map φ).det = φ S.det := (φ.map_det S).symm
    rw [hdet, map_ne_zero] at hUnit
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hUnit)
    have he : B = pack U := Units.ext (hB.trans (hpack U hU).symm)
    exact ⟨U, hU, fun p => (ht U p).symm.trans (he ▸ h p)⟩
  · rintro ⟨U, hU, h⟩
    exact ⟨pack U, hpack U hU, fun p => (ht U p).trans (h p)⟩

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w
local notation "Q" => Fin (numParams a a′ z)
local notation "V" => ScalarGraphVar a a′ z
local notation "CIdx" => ChartAnchorVar u v w

/-- The scalar graph variables in the chart groups used by the cyclic algebra. -/
def scalarCyclicVarEquiv : V ≃ CIdx :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (AllowedPos z))).trans
    (Equiv.sumAssoc (Fin (paramCount a z)) (Fin (paramCount a′ z)) (AllowedPos z))

/-- A parameter of the first chart corresponds to the same parameter of the first chart group. -/
@[simp] theorem scalarCyclicVarEquiv_first (i : Fin (paramCount a z)) :
    scalarCyclicVarEquiv u v w (Sum.inl (Fin.castAdd (paramCount a′ z) i)) = Sum.inl i := by
  change scalarCyclicVarEquiv u v w (Sum.inl (finSumFinEquiv (Sum.inl i))) = Sum.inl i
  change Equiv.sumAssoc _ _ _ (Sum.inl (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A parameter of the second chart corresponds to the same parameter of the second chart group. -/
@[simp] theorem scalarCyclicVarEquiv_second (i : Fin (paramCount a′ z)) :
    scalarCyclicVarEquiv u v w (Sum.inl (Fin.natAdd (paramCount a z) i)) = Sum.inr (Sum.inl i) := by
  change scalarCyclicVarEquiv u v w (Sum.inl (finSumFinEquiv (Sum.inr i))) = Sum.inr (Sum.inl i)
  change Equiv.sumAssoc _ _ _ (Sum.inl (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- An anchor variable corresponds to the same anchor variable. -/
@[simp] theorem scalarCyclicVarEquiv_anchor (i : AllowedPos z) :
    scalarCyclicVarEquiv u v w (Sum.inr i) = Sum.inr (Sum.inr i) := rfl

local notation "SF" => FractionRing (MvPolynomial V F)
local notation "CF" => FractionRing (MvPolynomial CIdx F)
local notation "chartVarEquiv" => scalarCyclicVarEquiv u v w
/-- The renaming of indeterminates along `scalarCyclicVarEquiv`, on the rational function fields. -/
noncomputable def scalarCyclicRename : SF →+* CF :=
  renameFraction chartVarEquiv (scalarCyclicVarEquiv u v w).injective

local notation "ι" => scalarCyclicRename (F := F) u v w

/-- The cyclic scalar incidence is the same integral incidence in the
numbering where the two chart groups and anchors are separate. -/
theorem scalarCyclicIncidence_eq_renamedIntegral :
    scalarCyclicIncidence (u := u) (v := v) (w₀ := w) (F := F) =
      ((scalarGraphInc a a′ z).map (scalarIntegralGraphMap (F := F) a a′ z)).map ι := by
  let x (i : Fin (paramCount a z)) : CF := scalarCyclicMonomial (F := F) (Sum.inl i)
  let y (i : Fin (paramCount a′ z)) : CF := scalarCyclicMonomial (F := F) (Sum.inr (Sum.inl i))
  let q (j : Q) : CF := scalarCyclicMonomial (F := F) (chartVarEquiv (Sum.inl j))
  have hX : xPart (paramCount a z) q = extendParams x := by
    funext j
    by_cases hj : j < paramCount a z
    · have hd : j < numParams a a′ z := by unfold numParams; omega
      have hh : j < numParams a a′ z ∧ j < paramCount a z := ⟨hd, hj⟩
      simp only [xPart, extendParams, dite_eq_left hh, dite_eq_left hj]
      change q (Fin.castAdd (paramCount a′ z) ⟨j, hj⟩) = x ⟨j, hj⟩
      simp only [q, x, scalarCyclicVarEquiv_first]
    · simp [xPart, extendParams, hj]
  have hY : yPart (paramCount a z) q = extendParams y := by
    funext j
    by_cases hj : j < paramCount a′ z
    · have hd : paramCount a z + j < numParams a a′ z := by unfold numParams; omega
      simp only [yPart, extendParams, dite_eq_left hd, dite_eq_left hj]
      change q (Fin.natAdd (paramCount a z) ⟨j, hj⟩) = y ⟨j, hj⟩
      simp only [q, y, scalarCyclicVarEquiv_second]
    · have hd : ¬ paramCount a z + j < numParams a a′ z := by unfold numParams; omega
      simp [yPart, extendParams, hd, hj]
  change Incidence.operator a a′ z (extendParams x) (extendParams y) = _
  rw [← hX, ← hY, Incidence.operator_eq_paramMatrix]
  change paramMatrix a a′ z q =
    (((formalMatZ a a′ z).map (rename Sum.inl).toRingHom).map
      (scalarIntegralGraphMap (F := F) a a′ z)).map ι
  rw [formalMatZ, paramMatrix_map, paramMatrix_map, paramMatrix_map]
  congr 1
  funext j
  change q j = ι (algebraMap (MvPolynomial V F) SF
    ((rename Sum.inl (X j)).map (Int.castRingHom F)))
  rw [rename_X, map_X, scalarCyclicRename, renameFraction_algebraMap, rename_X]
  rfl

/-- The cyclic scalar test agrees with the integral chart graph over its coefficient field. -/
theorem scalarCyclicMinTest_iff_integral
    (L : Label n (numParams a a′ z)) (W : Q → ℝ) (T : AllowedPos z → ℝ) (ω : LowerPos n → ℝ) :
    let β := Sum.elim W T ∘ (scalarCyclicVarEquiv u v w).symm
    ScalarMinGraphTest (weightedGaussFrac (zeroConstantValuation (K := F)) (gaussCosts β))
      (scalarCyclicIncidence (F := F) (u := u) (v := v) (w₀ := w)) (anchorRows z L)
      (fun q => β (Sum.inr (Sum.inr q))) ω ↔
        ScalarMinGraphTest
          (weightedGaussFrac zeroConstantValuation (gaussCosts (Sum.elim W T)))
          ((scalarGraphInc a a′ z).map (scalarIntegralGraphMap (F := F) a a′ z))
          (anchorRows z L) T ω := by
  let β := Sum.elim W T ∘ (scalarCyclicVarEquiv u v w).symm
  let ν : AddValuation SF (WithTop ℝ) :=
    weightedGaussFrac zeroConstantValuation (gaussCosts (Sum.elim W T))
  let μ : AddValuation CF (WithTop ℝ) := weightedGaussFrac zeroConstantValuation (gaussCosts β)
  have hcost : β ∘ chartVarEquiv = Sum.elim W T := by
    funext j
    simp [β]
  have hT : (fun q => β (Sum.inr (Sum.inr q))) = T := by
    funext j
    rw [← scalarCyclicVarEquiv_anchor u v w j]
    exact congrFun hcost (Sum.inr j)
  have hw (m : V →₀ ℕ) :
      gaussCosts β (m.mapDomain chartVarEquiv) = gaussCosts (Sum.elim W T) m := by
    rw [gaussCosts_mapDomain, hcost]
  have hVal (x : SF) : μ (ι x) = ν x :=
    weightedGaussFrac_rename_of_costs chartVarEquiv (scalarCyclicVarEquiv u v w).injective
      zeroConstantValuation (gaussCosts β) (gaussCosts (Sum.elim W T)) hw x
  change ScalarMinGraphTest μ (scalarCyclicIncidence (F := F)) (anchorRows z L)
    (fun q => β (Sum.inr (Sum.inr q))) ω ↔ _
  rw [hT, scalarCyclicIncidence_eq_renamedIntegral]
  exact scalarMinGraphTest_map_valuation ν μ ι hVal _ (anchorRows z L) T ω

/-- The cyclic scalar test in prime characteristic agrees with the reduced Cramer test. -/
theorem scalarCyclicMinTest_iff_reduced_of_prime (p : ℕ) [Fact p.Prime] [CharP F p]
    (L : Label n (numParams a a′ z)) (W : Q → ℝ) (T : AllowedPos z → ℝ) (ω : LowerPos n → ℝ) :
    let β := Sum.elim W T ∘ (scalarCyclicVarEquiv u v w).symm
    ScalarMinGraphTest (weightedGaussFrac (zeroConstantValuation (K := F)) (gaussCosts β))
      (scalarCyclicIncidence (F := F) (u := u) (v := v) (w₀ := w)) (anchorRows z L)
      (fun q => β (Sum.inr (Sum.inr q))) ω ↔
        reducedGraphTest p (gaussCosts (Sum.elim W T)) (scalarGraphNum a a′ z L)
          (scalarGraphDen a a′ z L) ω :=
  (scalarCyclicMinTest_iff_integral (F := F) u v w L W T ω).trans
    (scalarMinGraphTest_iff_reduced (F := F) p a a′ z L W T ω)

end Counting.GaussSeries
