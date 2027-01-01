module

public import SchubertCounting.Paper.CountingIncidenceFiberFlags
public import SchubertCounting.Paper.CountingResidueTorusPoints
public import SchubertCounting.FlagVarieties.Foundations.Schemes.AffinePointAlgebraHom

/-! # The incidence fibre in the Deodhar parameter torus -/

@[expose] public section

namespace Counting.Incidence

open AlgebraicGeometry CategoryTheory FlagVarieties Matrix MvPolynomial BruhatIntervals.TypeA

noncomputable section

universe u

variable {n : ℕ} {k : Type u} [CommRing k]
variable (a a' z : Equiv.Perm (Fin n))

local notation "Param" => Fin (numParams a a' z)
local notation "Pol" => MvPolynomial Param k
local notation "Torus" => MonoidAlgebra k (Multiplicative (Param → ℤ))

private theorem chartIncidenceConjugate_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T : Matrix (Fin n) (Fin n) R) (q : Param → R) :
    (chartIncidenceConjugate a a' z T q).map f =
      chartIncidenceConjugate a a' z (T.map f) (f ∘ q) := by
  have hx : f ∘ xPart (paramCount a z) q = xPart (paramCount a z) (f ∘ q) := by
    funext i
    simp only [Function.comp_apply, xPart]
    split_ifs <;> simp
  have hy : f ∘ yPart (paramCount a z) q = yPart (paramCount a z) (f ∘ q) := by
    funext i
    simp only [Function.comp_apply, yPart]
    split_ifs <;> simp
  have hX (x : ℕ → R) : (shearXInv a z x).map f = shearXInv a z (f ∘ x) :=
    shearListInv_map f 1 (insertionWord a) (scanChoices a z) x
  have hY (y : ℕ → R) : (shearX a' z y).map f = shearX a' z (f ∘ y) :=
    shearList_map f 1 (insertionWord a') (scanChoices a' z) y
  rw [chartIncidenceConjugate, chartIncidenceConjugate, Matrix.map_mul, Matrix.map_mul,
      hX, hY, hx, hy]

/-- The excluded entries of the relative frame give the polynomial equations on the chart. -/
def chartIncidenceEquation (T : Matrix (Fin n) (Fin n) k)
    (e : IncidenceExcludedPos z) : Pol :=
  chartIncidenceConjugate a a' z (T.map C) MvPolynomial.X e.val.row e.val.col

/-- The polynomials evaluate to the forbidden entries over any coefficient algebra. -/
theorem chartIncidenceEquation_aeval {S : Type*} [CommRing S] [Algebra k S]
    (T : Matrix (Fin n) (Fin n) k) (q : Param → S) (e : IncidenceExcludedPos z) :
    aeval q (chartIncidenceEquation a a' z T e) =
      chartIncidenceConjugate a a' z (T.map (algebraMap k S)) q e.val.row e.val.col := by
  let φ : Pol →+* S := (aeval q).toRingHom
  change ((chartIncidenceConjugate a a' z (T.map C) MvPolynomial.X).map φ) e.val.row e.val.col = _
  have hC : (⇑φ ∘ ⇑(MvPolynomial.C : k →+* Pol)) = ⇑(algebraMap k S) := funext (aeval_C q)
  have hX : φ ∘ MvPolynomial.X = q := funext (aeval_X q)
  rw [chartIncidenceConjugate_map, Matrix.map_map, hC, hX]

/-- The incidence equations on the chart, numbered by an enumeration of the excluded
positions. -/
def chartIncidenceEquationAt (T : Matrix (Fin n) (Fin n) k)
    (i : Fin (Fintype.card (IncidenceExcludedPos z))) : Pol :=
  chartIncidenceEquation a a' z T ((Fintype.equivFin (IncidenceExcludedPos z)).symm i)

/-- The ideal of the incidence equation fibre in the parameter torus. -/
def chartIncidenceTorusIdeal (T : Matrix (Fin n) (Fin n) k) : Ideal Torus :=
  Ideal.ofList (List.ofFn (polynomialToLaurentTorus k ∘ chartIncidenceEquationAt a a' z T))

/-- The coordinate algebra of the chart fibre, retaining its full scheme structure. -/
abbrev ChartIncidenceAlgebra (T : Matrix (Fin n) (Fin n) k) :=
  Torus ⧸ chartIncidenceTorusIdeal a a' z T

/-- The fibre of the incidence equations in the product of the parameter tori. -/
def chartIncidenceFiber (T : Matrix (Fin n) (Fin n) k) : Scheme :=
  Spec (.of (ChartIncidenceAlgebra a a' z T))

/-- The chart incidence algebra is of finite type over `k`. -/
instance chartIncidenceAlgebra_finiteType (T : Matrix (Fin n) (Fin n) k) :
    Algebra.FiniteType k (ChartIncidenceAlgebra a a' z T) := by
  let _ : Algebra.FinitePresentation k Torus := multiplicativeLaurent_finitePresentation k
  infer_instance

/-- The universal coordinate of the incidence fibre on a given parameter. -/
def chartIncidenceCoordinate (T : Matrix (Fin n) (Fin n) k) (i : Param) :
    ChartIncidenceAlgebra a a' z T :=
  Ideal.Quotient.mk _ (polynomialToLaurentTorus k (X i))

/-- Arbitrary algebra points of the incidence fibre are unit tuples with the forbidden
entries of the relative frame equal to zero. -/
def chartIncidenceAlgebraPoints {S : Type*} [CommRing S] [Algebra k S]
    (T : Matrix (Fin n) (Fin n) k) :
    (ChartIncidenceAlgebra a a' z T →ₐ[k] S) ≃
      {q : Param → S // (∀ i, IsUnit (q i)) ∧
        ∀ e : IncidenceExcludedPos z,
          chartIncidenceConjugate a a' z (T.map (algebraMap k S)) q e.val.row e.val.col = 0} := by
  let E := Fintype.equivFin (IncidenceExcludedPos z)
  refine (laurentEquationPointsEquiv k S (chartIncidenceEquationAt a a' z T)).trans ?_
  refine
    { toFun := fun q => ⟨q.val.val, q.val.property, fun e => ?_⟩
      invFun := fun q => ⟨⟨q.val, q.property.1⟩, fun i => ?_⟩
      left_inv := fun q => Subtype.ext (Subtype.ext rfl)
      right_inv := fun q => Subtype.ext rfl }
  · have h := q.property (E e)
    change aeval q.val.val (chartIncidenceEquation a a' z T (E.symm (E e))) = 0 at h
    rwa [E.symm_apply_apply, chartIncidenceEquation_aeval] at h
  · change aeval q.val (chartIncidenceEquation a a' z T (E.symm i)) = 0
    rw [chartIncidenceEquation_aeval]
    exact q.property.2 (E.symm i)

/-- An algebra map evaluates a universal parameter at its corresponding torus coordinate. -/
theorem chartIncidenceAlgebraPoints_coordinate {S : Type*} [CommRing S] [Algebra k S]
    (T : Matrix (Fin n) (Fin n) k) (f : ChartIncidenceAlgebra a a' z T →ₐ[k] S) (i : Param) :
    (chartIncidenceAlgebraPoints a a' z T f).val i = f (chartIncidenceCoordinate a a' z T i) :=
  rfl

/-- An invertible upper triangular relative frame is an upper Borel factor. -/
theorem upperBorel_of_triangular_isUnit_det {B : Matrix (Fin n) (Fin n) k}
    (hB : B.IsUpperTriangular) (hDet : IsUnit B.det) : InUpperBorel B := by
  refine ⟨hB, ?_⟩
  rw [Matrix.det_of_isUpperTriangular hB] at hDet
  exact IsUnit.prod_univ_iff.mp hDet

/-- The same equations give the upper Borel transition used in the pair coordinates. -/
theorem chartIncidence_forbidden_iff_borel
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) k) (hT : IsLowerTri T) (hU : IsUnit T.det)
    (q : Param → k) :
    (∀ e : IncidenceExcludedPos z, chartIncidenceConjugate a a' z T q e.val.row e.val.col = 0) ↔
      ∃ b, InUpperBorel b ∧ T * chartMatrix a' z (yPart (paramCount a z) q) =
        chartMatrix a z (xPart (paramCount a z) q) * b := by
  apply (chartIncidence_forbidden_iff_flags hz hz' hT hU q).trans
  rw [matrixFlag_eq_iff]
  let F := chartMatrix a z (xPart (paramCount a z) q)
  let G := chartMatrix a' z (yPart (paramCount a z) q)
  let B := F⁻¹ * (T * G)
  have hF : IsUnit F.det := chartMatrix_det_isUnit hz _
  have hG : IsUnit G.det := chartMatrix_det_isUnit hz' _
  have hB : IsUnit B.det := by
    rw [show B = F⁻¹ * (T * G) from rfl, Matrix.det_mul, Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hF).mul (hU.mul hG)
  change B.IsUpperTriangular ↔ ∃ b, InUpperBorel b ∧ T * G = F * b
  constructor
  · intro h
    refine ⟨B, upperBorel_of_triangular_isUnit_det h hB, ?_⟩
    change T * G = F * (F⁻¹ * (T * G))
    rw [Matrix.mul_nonsing_inv_cancel_left F _ hF]
  · rintro ⟨b, hb, h⟩
    change (F⁻¹ * (T * G)).IsUpperTriangular
    rw [h, Matrix.nonsing_inv_mul_cancel_left F _ hF]
    exact hb.1

/-- Over a field the algebra represents the same chart solutions used in the counting theorem. -/
def chartIncidenceAlgebraFieldPoints {K : Type u} [Field K]
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T) (hU : IsUnit T.det) :
    (ChartIncidenceAlgebra a a' z T →ₐ[K] K) ≃ {q : Param → K // ChartSolution a a' z T q} := by
  have hMap : T.map (algebraMap K K) = T := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply]
  refine (chartIncidenceAlgebraPoints a a' z T).trans
      (Equiv.subtypeEquiv (Equiv.refl _) fun q => ?_)
  change ((∀ i, IsUnit (q i)) ∧ ∀ e : IncidenceExcludedPos z,
      chartIncidenceConjugate a a' z (T.map (algebraMap K K)) q e.val.row e.val.col = 0) ↔
    ChartSolution a a' z T q
  rw [hMap, chartIncidence_forbidden_iff_borel a a' z hz hz' T hT hU, ChartSolution]
  simp only [isUnit_iff_ne_zero]

end

end Counting.Incidence
