module

public import SchubertCounting.Paper.CountingGaussTransferSplitSeries
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending a finite division-ring basis to central series

Adjoining central series variables to the cyclic algebra retains its finite
basis. The coefficients of a series expand in that basis, and the same
finite coordinate expansion reconstructs the series.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Module

variable {G k D ι : Type*} [CommGroup G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable [Field k] [DivisionRing D] [Algebra k D] [Fintype ι]

/-- Series over a commutative ordered group and a field have commutative
convolution. -/
noncomputable scoped instance commSeriesField : Field (MNSeries G k) where
  __ := (inferInstance : DivisionRing (MNSeries G k))
  mul_comm x y := by
    apply MNSeries.ext
    funext a
    rw [coeff_mul x y, coeff_mul_right y x]
    exact finsum_congr fun q => by rw [mul_comm q⁻¹ a, mul_comm (x.coeff q)]

/-- Series of central coefficients act centrally on the series division ring. -/
noncomputable scoped instance centralSeriesAlgebra : Algebra (MNSeries G k) (MNSeries G D) where
  algebraMap := mapCoeffHom (algebraMap k D)
  smul a x := mapCoeffHom (algebraMap k D) a * x
  smul_def' _ _ := rfl
  commutes' a x := by
    apply MNSeries.ext
    funext t
    rw [coeff_mul, coeff_mul_right]
    apply finsum_congr
    intro q
    simp only [coeff_mapCoeffHom]
    rw [mul_comm q⁻¹ t]
    exact Algebra.commutes _ _

/-- Read a basis coordinate in each coefficient of a series. -/
noncomputable def seriesBasisCoord (b : Basis ι k D) (i : ι) (f : MNSeries G D) : MNSeries G k :=
  mapCoeffAdd (b.coord i).toAddMonoidHom f

/-- Expand a series from its finite family of series coordinates. -/
noncomputable def seriesBasisExpand (b : Basis ι k D) (x : ι → MNSeries G k) : MNSeries G D :=
  ∑ i, algebraMap (MNSeries G k) (MNSeries G D) (x i) * C (b i)

private theorem coeff_seriesBasisExpand (b : Basis ι k D) (x : ι → MNSeries G k) (g : G) :
    (seriesBasisExpand b x).coeff g = ∑ i, (x i).coeff g • b i := by
  let f (i : ι) : MNSeries G D := algebraMap (MNSeries G k) (MNSeries G D) (x i) * C (b i)
  change (∑ i, f i).coeff g = _
  have hf : (∑ i, f i).coeff g = ∑ i, (f i).coeff g :=
    map_sum (coeffHom g : MNSeries G D →+ D) f Finset.univ
  rw [hf]
  apply Finset.sum_congr rfl
  intro i _
  change (algebraMap (MNSeries G k) (MNSeries G D) (x i) * C (b i)).coeff g =
    (x i).coeff g • b i
  rw [C_apply, coeff_mul_single, inv_one, mul_one, Algebra.smul_def]
  rfl

/-- A series is recovered from its coordinates in the basis `b`. -/
theorem seriesBasisExpand_coord (b : Basis ι k D) (f : MNSeries G D) :
    seriesBasisExpand b (fun i => seriesBasisCoord b i f) = f := by
  apply MNSeries.ext
  funext g
  rw [coeff_seriesBasisExpand]
  change ∑ i, b.repr (f.coeff g) i • b i = f.coeff g
  exact b.sum_repr _

/-- The coordinates of the expansion of `x` in the basis `b` are the entries of `x`. -/
theorem seriesBasisCoord_expand (b : Basis ι k D) (x : ι → MNSeries G k) (i : ι) :
    seriesBasisCoord b i (seriesBasisExpand b x) = x i := by
  classical
  apply MNSeries.ext
  funext g
  change b.coord i ((seriesBasisExpand b x).coeff g) = (x i).coeff g
  rw [coeff_seriesBasisExpand, map_sum]
  simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Ne.symm hij]
  · simp

/-- The original finite basis gives an equivalence over the central series
field, with a finite family of series coordinates. -/
noncomputable def seriesBasisEquiv (b : Basis ι k D) :
    (ι → MNSeries G k) ≃ₗ[MNSeries G k] MNSeries G D where
  toFun := seriesBasisExpand b
  invFun f i := seriesBasisCoord b i f
  left_inv x := funext fun i => seriesBasisCoord_expand b x i
  right_inv := seriesBasisExpand_coord b
  map_add' x y := by
    simp only [seriesBasisExpand, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [seriesBasisExpand, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply, Algebra.smul_def]

/-- The constant basis vectors form a basis after adjoining central series. -/
noncomputable def seriesBasis (b : Basis ι k D) :
    Basis ι (MNSeries G k) (MNSeries G D) :=
  Basis.ofEquivFun (seriesBasisEquiv b).symm

end Counting.GaussSeries
