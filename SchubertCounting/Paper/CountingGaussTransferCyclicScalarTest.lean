module

public import SchubertCounting.Paper.CountingGaussTransferCyclicFixedScalar
public import SchubertCounting.Paper.CountingGaussTransferCyclicAnchorData
public import SchubertCounting.Paper.CountingGaussTransferIdentityTensorTest
public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution

/-! The zero-increment split graph test is the scalar Gauss graph test. -/

@[expose] public section

namespace Counting.GaussSeries

open Matrix MvPolynomial Incidence Set
open scoped Kronecker

variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}
variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀
local notation "Idx" => ChartAnchorVar u v w₀
local notation "BIdx" => (c × c)
local notation "Cols" => (AllowedPos z × BIdx)
local notation "Vars" => CyclicPathVar u v w₀ c
local notation "Fix" => CyclicFixedVar u v w₀ c
local notation "S" => MvPolynomial (ChartAnchorVar u v w₀) F
local notation "SF" => FractionRing (MvPolynomial (ChartAnchorVar u v w₀) F)
local notation "P₀" => MvPolynomial (CyclicFixedVar u v w₀ c) F
local notation "RF₀" => FractionRing (MvPolynomial (CyclicFixedVar u v w₀ c) F)
local notation "i₀" => (Sum.inl : Idx → Fix)
local notation "j₀" => (Sum.inr : Cols → Fix)
local notation "i₁" => (cyclicFixedInclusion : Fix → Vars)
local notation "hi₁" => (cyclicFixedInclusion_injective : Function.Injective i₁)
local notation "scalarMap" => (renameFraction (F := F) i₀ Sum.inl_injective)

/-- The scalar central monomial for a parameter or anchor. -/
noncomputable def scalarCyclicMonomial (i : Idx) : SF :=
  algebraMap S SF (X i)

/-- The central scalar chart incidence before adjoining anchor matrix coordinates. -/
noncomputable def scalarCyclicIncidence : Matrix (LowerPos n) (AllowedPos z) SF :=
  Incidence.operator a a′ z (extendParams fun i => scalarCyclicMonomial (Sum.inl i))
    (extendParams fun i => scalarCyclicMonomial (Sum.inr (Sum.inl i)))

private theorem map_extendedParams {R E : Type*} [Ring R] [Ring E] (f : R →+* E)
    {d : ℕ} (x : Fin d → R) : f ∘ extendParams x = extendParams (f ∘ x) := by
  funext i
  simp only [Function.comp_apply, extendParams]
  split_ifs <;> simp

omit [Fintype c] [DecidableEq c] in
/-- The scalar chart incidence over the retained field is the image of
the incidence over the central variable field. -/
theorem scalarCyclicIncidence_map :
    (scalarCyclicIncidence (F := F)).map scalarMap = cyclicFixedScalarIncidence := by
  rw [scalarCyclicIncidence, Incidence.operator_map, map_extendedParams, map_extendedParams]
  change Incidence.operator a a′ z
      (extendParams fun i => scalarMap (scalarCyclicMonomial (Sum.inl i)))
      (extendParams fun i => scalarMap (scalarCyclicMonomial (Sum.inr (Sum.inl i)))) =
    Incidence.operator a a′ z
      (extendParams fun i => algebraMap P₀ RF₀ (X (i₀ (Sum.inl i))))
      (extendParams fun i => algebraMap P₀ RF₀ (X (i₀ (Sum.inr (Sum.inl i)))))
  simp only [scalarCyclicMonomial, renameFraction_algebraMap, rename_X]

private noncomputable def scalarConst : F →+* SF :=
  (algebraMap S SF).comp MvPolynomial.C

private noncomputable def scalarEndpointWeight (β : Idx → ℝ) : (Fix →₀ ℕ) →+ ℝ :=
  (gaussCosts (cyclicCoordinateCost (c := c) β)).comp (Finsupp.mapDomain.addMonoidHom i₁)

omit [Fintype c] [DecidableEq c] in
private theorem scalarEndpointWeight_incl (β : Idx → ℝ) :
    (scalarEndpointWeight (c := c) β).comp (Finsupp.mapDomain.addMonoidHom i₀) = gaussCosts β := by
  apply AddMonoidHom.ext
  intro d
  change gaussCosts (cyclicCoordinateCost (c := c) β)
      ((d.mapDomain i₀).mapDomain i₁) = gaussCosts β d
  rw [gaussCosts_mapDomain, gaussCosts_mapDomain]
  rfl

omit [DecidableEq c] in
private theorem val_endpoint_X (β : Idx → ℝ) (i : Fix) :
    cyclicFixedVal (F := F) β (algebraMap P₀ RF₀ (X i)) =
      ↑(cyclicCoordinateCost (c := c) β (i₁ i)) := by
  rw [cyclicFixedVal, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply]
  change weightedGaussVal zeroConstantValuation (scalarEndpointWeight (c := c) β) (X i) = _
  have h : scalarEndpointWeight (c := c) β = gaussCosts (cyclicCoordinateCost (c := c) β ∘ i₁) := by
    apply AddMonoidHom.ext
    intro d
    exact gaussCosts_mapDomain i₁ _ d
  rw [h, weightedGaussVal_X, Function.comp_apply]

omit [DecidableEq c] in
private theorem val_endpoint_constant (β : Idx → ℝ) (x : F) :
    cyclicFixedVal β (scalarMap (scalarConst x)) = zeroConstantValuation x := by
  change cyclicFixedVal β (scalarMap (algebraMap S SF (C x))) = _
  rw [renameFraction_algebraMap, rename_C, cyclicFixedVal, weightedGaussFrac_algebraMap,
    ← weightedGaussVal_apply, weightedGaussVal_C]

private theorem cyclicFixedAnchors_eq_split (φ : D →+* Matrix c c F) (b : BIdx → D)
    (Q : (Matrix BIdx BIdx F)ˣ)
    (hQ : ∀ i j : BIdx, (Q : Matrix BIdx BIdx F) i j = φ (b j) i.1 i.2) :
    cyclicFixedAnchors φ b =
      splitAnchorVector scalarMap
          (fun (q : AllowedPos z) => scalarCyclicMonomial (Sum.inr (Sum.inr q)))
        ((Q : Matrix BIdx BIdx F).map scalarConst)
        (fun q : Cols => algebraMap P₀ RF₀ (X (j₀ q))) := by
  have hx (i : Fix) : killCompl (R := F) hi₁ (X (i₁ i)) = X i := by
    conv_lhs => rw [← rename_X i₁ i, killCompl_rename_app]
  funext q
  change algebraMap P₀ RF₀ (killCompl hi₁ (cyclicPathAnchorsPoly φ b q)) = _
  rw [cyclicPathAnchorsPoly_formula]
  change algebraMap P₀ RF₀ (killCompl hi₁ (X (i₁ (i₀ (Sum.inr (Sum.inr q.1)))) *
    ∑ k : BIdx, C (φ (b k) q.2.1 q.2.2) * X (i₁ (j₀ (q.1, k))))) = _
  simp only [map_mul, map_sum, hx, killCompl_C, splitAnchorVector, Matrix.map_apply,
    scalarCyclicMonomial, renameFraction_algebraMap, rename_X, scalarConst, RingHom.comp_apply,
    rename_C, hQ]

variable [Nonempty c]

end Counting.GaussSeries
