module

public import SchubertCounting.Paper.CountingGaussTransferCyclicAlgebra
public import SchubertCounting.Paper.CountingGaussTransferCyclicBasis
public import SchubertCounting.SkewFields.LetterRankOuter

/-!
# Laurent coordinates for the split cyclic algebra

The finite constant extension basis expands coefficientwise over the base
Laurent field. Combining it with the wrapped cyclic diagonals identifies the
coordinates in the division algebra with the split coordinates used for
generic tensor substitution.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section CommutativeLaurent

variable {K : Type*} [Field K]

/-- Laurent series in the central wrap parameter over field coefficients. -/
noncomputable scoped instance laurCommField : Field (Laur K) where
  __ := (inferInstance : DivisionRing (Laur K))
  mul_comm x y := by
    apply MNSeries.ext
    funext a
    rw [MNSeries.coeff_mul x y, MNSeries.coeff_mul_right y x]
    exact finsum_congr fun q => by rw [mul_comm q⁻¹ a, mul_comm (x.coeff q)]

end CommutativeLaurent

section LaurentCoordinates

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι]

/-- Embed the base Laurent coefficients into the extended Laurent field. -/
noncomputable def laurBaseMap : Laur k →+* Laur L :=
  MNSeries.mapCoeffHom (algebraMap k L)

/-- Read the coefficient along a constant extension basis vector. -/
noncomputable def laurCoordinate (b : Basis ι k L) (i : ι) (x : Laur L) : Laur k :=
  MNSeries.mapCoeffAdd (b.coord i).toAddMonoidHom x

/-- Expand a Laurent coefficient in the constant extension basis. -/
noncomputable def laurExpand (b : Basis ι k L) (x : ι → Laur k) : Laur L :=
  ∑ i, laurBaseMap (x i) * MNSeries.C (b i)

private theorem coeffL_laurExpand (b : Basis ι k L) (x : ι → Laur k) (q : ℤ) :
    coeffL (laurExpand b x) q = ∑ i, coeffL (x i) q • b i := by
  rw [laurExpand, coeffL_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeffL_mul_C, Algebra.smul_def]
  rfl

/-- Expanding the Laurent basis coordinates recovers the original coefficient. -/
theorem laurExpand_laurCoordinate (b : Basis ι k L) (x : Laur L) :
    laurExpand b (fun i => laurCoordinate b i x) = x := by
  apply laur_ext
  intro q
  rw [coeffL_laurExpand]
  change ∑ i, b.repr (coeffL x q) i • b i = coeffL x q
  exact b.sum_repr _

/-- Reading a Laurent basis coordinate recovers its coefficient. -/
theorem laurCoordinate_laurExpand (b : Basis ι k L) (x : ι → Laur k) (i : ι) :
    laurCoordinate b i (laurExpand b x) = x i := by
  classical
  apply laur_ext
  intro q
  change b.coord i (coeffL (laurExpand b x) q) = coeffL (x i) q
  rw [coeffL_laurExpand, map_sum]
  simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Ne.symm hij]
  · simp

private theorem cycMap_laurBaseMap (τ : L ≃ₐ[k] L) (x : Laur k) :
    cycMap τ.toRingHom (laurBaseMap x) = laurBaseMap x := by
  apply laur_ext
  intro q
  exact τ.commutes (coeffL x q)

private theorem cycMap_laurExpand (τ : L ≃ₐ[k] L) (b : Basis ι k L) (x : ι → Laur k) :
    cycMap τ.toRingHom (laurExpand b x) =
      ∑ i, laurBaseMap (x i) * MNSeries.C (τ (b i)) := by
  simp only [laurExpand, map_sum, map_mul, cycMap_laurBaseMap, cycMap_C]
  rfl

end LaurentCoordinates

section CyclicCoordinates

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {m : ℕ}

/-- Every element of the cyclic division algebra has unique wrapped Laurent
coordinates in the constant extension basis. -/
noncomputable def cyclicLaurCoordinateEquiv (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (b : Basis (Fin (m + 1)) k L) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur k) ≃ cycS (scalarCyclicRho σ) (m := m) where
  toFun x := ⟨cyclicLaurMatrix σ (fun q => laurExpand b (x q)), cyclicLaurMatrix_mem σ hσ _⟩
  invFun y := fun q l => laurCoordinate b l ((↑y : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) q 0)
  left_inv x := by
    apply Matrix.ext
    intro q l
    change laurCoordinate b l (cyclicLaurMatrix σ (fun q => laurExpand b (x q)) q 0) = x q l
    rw [cyclicLaurMatrix_first_col, laurCoordinate_laurExpand]
  right_inv y := by
    apply Subtype.ext
    change cyclicLaurMatrix σ (fun q => laurExpand b fun l => laurCoordinate b l
      ((↑y : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) q 0)) = ↑y
    conv_rhs => rw [scalarCyclic_eq_cyclicLaurMatrix σ hσ y]
    congr 1
    funext q
    exact laurExpand_laurCoordinate b _

/-- The splitting representation of a cyclic element is the wrapped
Galois-basis transformation applied to its Laurent coordinates. -/
theorem cyclicLaurCoordinateEquiv_split (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (b : Basis (Fin (m + 1)) k L) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur k)) :
    (cyclicLaurCoordinateEquiv σ hσ b x : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) =
      cyclicCoordinateEval ((galMat σ b).map MNSeries.C)
        (Units.mk0 (piPow 1 : Laur L) piPow_one_ne_zero) (x.map laurBaseMap) := by
  apply Matrix.ext
  intro p q
  change cyclicLaurMatrix σ (fun q => laurExpand b (x q)) p q = _
  rw [cyclicLaurMatrix, cycMap_laurExpand]
  simp only [cyclicCoordinateEval, cyclicWrapFactor, Matrix.mulVec, dotProduct, Matrix.map_apply,
    galMat]
  have hw : (↑(if p < q then Units.mk0 (piPow 1 : Laur L) piPow_one_ne_zero else 1) : Laur L) =
      if p < q then piPow 1 else 1 := by
    split_ifs <;> rfl
  rw [hw, mul_comm]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

end CyclicCoordinates

end Counting
