module

public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution
public import SchubertCounting.Paper.CountingGaussTransferCommFraction
public import SchubertCounting.Paper.CountingGaussTransferNorm
public import SchubertCounting.Paper.CountingSpanChartDescent
public import SchubertCounting.Paper.CountingCyclicReadChart

/-! # A generic flag target in any characteristic -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Matrix GaussSeries

variable (n : ℕ) (k : Type) [Field k]

/-- The algebraic closure of the rational function field in the lower target entries. -/
abbrev GenericChartField := AlgebraicClosure (FractionRing (MvPolynomial (LowerPos n) k))

local notation "P" => MvPolynomial (LowerPos n) k
local notation "F" => FractionRing P
local notation "CField" => GenericChartField n k

/-- The inclusion of the polynomials in the lower target entries into the generic chart
field. -/
noncomputable def genericChartPolynomialMap : P →+* CField :=
  (algebraMap F CField).comp (algebraMap P F)

/-- The lower triangular matrix of coordinate variables over the generic chart field. -/
noncomputable def genericChartTarget : Matrix (Fin n) (Fin n) CField :=
  fun i j => if h : j ≤ i then genericChartPolynomialMap n k (X (LowerPos.mk i j h)) else 0

private theorem genericChartTarget_apply (e : LowerPos n) :
    genericChartTarget n k e.row e.col = genericChartPolynomialMap n k (X e) := by
  rw [genericChartTarget, dite_eq_left e.col_le_row]
  rfl

/-- The generic chart target is lower triangular. -/
theorem genericChartTarget_isLowerTri : IsLowerTri (genericChartTarget n k) := by
  intro i j h
  simp [genericChartTarget, not_le_of_gt h]

/-- Every lower entry of the generic chart target is nonzero. -/
theorem genericChartTarget_nonzero (e : LowerPos n) : genericChartTarget n k e.row e.col ≠ 0 := by
  rw [genericChartTarget_apply]
  have hinj : Function.Injective (genericChartPolynomialMap n k) :=
    (algebraMap F CField).injective.comp (IsFractionRing.injective P F)
  exact (map_ne_zero_iff _ hinj).mpr (X_ne_zero _)

/-- The generic chart field admits a real valuation with any prescribed values of
the coordinate variables, trivial on the coefficient field. -/
theorem exists_genericChartValuation (ω : LowerPos n → ℝ) :
    ∃ ν : AddValuation CField (WithTop ℝ),
      (fun e : LowerPos n => val0 ν (genericChartTarget n k e.row e.col)) = ω ∧
      ∀ c : k, c ≠ 0 → ν (algebraMap k CField c) = 0 := by
  let v : AddValuation F (WithTop ℝ) := weightedGaussFrac zeroConstantValuation (gaussCosts ω)
  obtain ⟨ν, hbase, -⟩ := exists_real_addVal_extension (E := CField) v
  have hp (p : P) : ν (genericChartPolynomialMap n k p) =
      weightedGauss zeroConstantValuation (gaussCosts ω) p := by
    change ν (algebraMap F CField (algebraMap P F p)) = _
    rw [hbase]
    exact weightedGaussFrac_algebraMap _ _ _
  refine ⟨ν, ?_, fun c hc => ?_⟩
  · funext e
    have h := genericChartTarget_nonzero n k e
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν h, genericChartTarget_apply, hp, ← weightedGaussVal_apply, weightedGaussVal_X]
  · rw [IsScalarTower.algebraMap_apply k F CField, IsScalarTower.algebraMap_apply k P F,
      MvPolynomial.algebraMap_eq]
    change ν (genericChartPolynomialMap n k (C c)) = _
    rw [hp, ← weightedGaussVal_apply, weightedGaussVal_C, zeroConstantValuation_of_ne hc]

variable {n k}

/-- A lower triangular matrix over an algebraically closed field whose lower entries are
algebraically independent is the image of the generic chart target under a ring
homomorphism. -/
theorem exists_genericChartEmbedding {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col)) :
    ∃ ψ : CField →+* K, (genericChartTarget n k).map ψ = T := by
  let x (e : LowerPos n) := T e.row e.col
  let f : P →+* K := (aeval x).toRingHom
  let ψ₁ : F →+* K := IsFractionRing.lift (g := f) hAlg
  let : Algebra F K := ψ₁.toAlgebra
  let ψ : CField →ₐ[F] K := IsAlgClosed.lift
  have hψ (p : P) : ψ (genericChartPolynomialMap n k p) = aeval x p := by
    change ψ (algebraMap F CField (algebraMap P F p)) = f p
    rw [AlgHom.commutes]
    exact IsFractionRing.lift_algebraMap hAlg p
  refine ⟨ψ.toRingHom, ?_⟩
  ext i j
  by_cases h : j ≤ i
  · rw [Matrix.map_apply]
    change ψ (if hl : j ≤ i then genericChartPolynomialMap n k (X (LowerPos.mk i j hl)) else 0) = _
    rw [dite_eq_left h]
    rw [hψ, aeval_X]
    rfl
  · have hl := lt_of_not_ge h
    rw [Matrix.map_apply, genericChartTarget_isLowerTri n k i j hl, map_zero, hT i j hl]

/-- Every algebraically independent lower target over an algebraically closed
extension has the same chart solutions as the geometric generic target once
the latter has finite fiber. -/
noncomputable def genericChartTargetEquiv {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    (hf : Finite {q // ChartSolution a a' z (genericChartTarget n k) q}) :
    {q // ChartSolution a a' z (genericChartTarget n k) q} ≃ {q // ChartSolution a a' z T q} := by
  let φ := (exists_genericChartEmbedding T hT hAlg).choose
  let S := genericChartTarget n k
  have hφ : S.map φ = T := (exists_genericChartEmbedding T hT hAlg).choose_spec
  let f (q : {q // ChartSolution a a' z S q}) : {q // ChartSolution a a' z T q} :=
    ⟨φ ∘ q.val, hφ ▸ q.property.map φ⟩
  refine Equiv.ofBijective f ⟨fun x y he => ?_, fun q => ?_⟩
  · exact Subtype.ext (funext fun i => φ.injective (congrFun (congrArg Subtype.val he) i))
  · let : Algebra CField K := φ.toAlgebra
    have hq : ChartSolution a a' z (S.map (algebraMap CField K)) q.val := hφ.symm ▸ q.property
    obtain ⟨r, hr, h⟩ := chartSolution_descend hz hz' (genericChartTarget_isLowerTri n k)
      (fun i => genericChartTarget_nonzero n k (LowerPos.mk i i le_rfl)) hf hq
    exact ⟨⟨r, hr⟩, Subtype.ext (funext h)⟩

end Counting

