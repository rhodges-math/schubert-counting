module

public import SchubertCounting.Paper.CountingRankFullGen

/-!
# Extension of constants for the second pencil

For fields `𝕜 ⊆ M ⊆ L`, the second pencil over `L` at the images of second matrices over `M` is
the extension of constants of the pencil over `M` (`secondPencil_extend`); the extensions compose
(`extendL_extendL`). The field `𝕜(Y)` embeds in `K(Y)` for `𝕜 ⊆ K` (`genExt`), sending the
generic second matrices to the generic second matrices (`genExt_rankGenSecond`).
-/

@[expose] public section

namespace Counting

namespace CostChange

open SkewFields Matrix MvPolynomial

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F]

section Compose

variable {M L : Type} [Field M] [Field L] [Algebra k M] [Algebra M L] [Algebra k L]
  [IsScalarTower k M L]

omit [Algebra k L] [IsScalarTower k M L] in
private theorem coe_extendD (y : SkewD M r) :
    ((extendD L r y : SkewD L r) : SeriesField L (Fin r) 0) =
      MNSeries.mapCoeffHom (algebraMap M L) (y : SeriesField M (Fin r) 0) := rfl

/-- Extensions of constants compose. -/
theorem extendL_extendL (x : Laur (SkewD k r)) :
    extendL (k := M) L r (extendL M r x) = extendL L r x := by
  rw [extendL_eq_mapL, extendL_eq_mapL, extendL_eq_mapL]
  ext j w
  rw [mapL, mapL, mapL, MNSeries.coeff_mapCoeffHom, MNSeries.coeff_mapCoeffHom,
    MNSeries.coeff_mapCoeffHom, coe_extendD, coe_extendD, coe_extendD,
    MNSeries.coeff_mapCoeffHom, MNSeries.coeff_mapCoeffHom, MNSeries.coeff_mapCoeffHom,
    IsScalarTower.algebraMap_apply k M L]

/-- **The second pencil under extension of constants.** -/
theorem secondPencil_extend (P : OptData k r s F) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) M) :
    P.secondPencil L (fun f => (Y f).map (algebraMap M L)) =
      (P.secondPencil M Y).map (extendL (k := M) L r) := by
  refine Matrix.ext fun p q => ?_
  simp only [OptData.secondPencil, Matrix.map_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, extendL_constL, rawMat_extend P (K := M), rawMat_extend P (K := L),
    Matrix.map_apply, Matrix.map_apply, extendL_extendL]

end Compose

section Gen

variable (K : Type) [Field K] [Algebra k K] (h : ℕ)

/-- The embedding `𝕜(Y) → K(Y)`. -/
noncomputable def genExt : GenSecond k F h →+* GenSecond K F h :=
  IsFractionRing.lift (A := MvPolynomial (F × Fin h × Fin h) k)
    (g := (algebraMap (MvPolynomial (F × Fin h × Fin h) K) (GenSecond K F h)).comp
      (MvPolynomial.map (algebraMap k K)))
    ((IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap k K).injective))

/-- `𝕜(Y)` as a subfield of `K(Y)`. -/
noncomputable abbrev genExtAlgebra : Algebra (GenSecond k F h) (GenSecond K F h) :=
  (genExt (F := F) K h).toAlgebra

omit [Fintype F] in
/-- `genExt` fixes the constants `𝕜`. -/
theorem genExt_algebraMap (c : k) :
    genExt (F := F) K h (algebraMap k (GenSecond k F h) c) = algebraMap k (GenSecond K F h) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (F × Fin h × Fin h) k), genExt,
    IsFractionRing.lift_algebraMap, RingHom.comp_apply, MvPolynomial.algebraMap_eq, map_C,
    IsScalarTower.algebraMap_apply k (MvPolynomial (F × Fin h × Fin h) K) (GenSecond K F h),
    MvPolynomial.algebraMap_apply]

omit [Fintype F] in
/-- `genExt` sends generic second matrices to generic second matrices. -/
theorem genExt_rankGenSecond (f : F) :
    (rankGenSecond k h f).map (genExt (F := F) K h) = rankGenSecond K h f := by
  ext p q
  rw [Matrix.map_apply, rankGenSecond, rankGenSecond, genExt, IsFractionRing.lift_algebraMap,
    RingHom.comp_apply, map_X]

attribute [local instance] genExtAlgebra

omit [Fintype F] in
/-- The tower `𝕜 ⊆ 𝕜(Y) ⊆ K(Y)`. -/
theorem genExt_isScalarTower : IsScalarTower k (GenSecond k F h) (GenSecond K F h) :=
  IsScalarTower.of_algebraMap_eq fun c => (genExt_algebraMap (F := F) K h c).symm

attribute [local instance] genExt_isScalarTower

/-- The generic second pencil over `K(Y)` is the extension of the one over `𝕜(Y)`. -/
theorem secondPencil_genExt (P : OptData k r s F) :
    P.secondPencil (GenSecond K F h) (rankGenSecond K h) =
      (P.secondPencil (GenSecond k F h) (rankGenSecond k h)).map
        (extendL (k := GenSecond k F h) (GenSecond K F h) r) := by
  rw [← secondPencil_extend]
  congr 1
  funext f
  exact (genExt_rankGenSecond K h f).symm

/-- **Transfer of invertibility and determinant orders from `𝕜(Y)` to `K(Y)`.** -/
theorem generic_extend (P : OptData k r s F) :
    (IsUnit (P.secondPencil (GenSecond K F h) (rankGenSecond K h)) ↔
      IsUnit (P.secondPencil (GenSecond k F h) (rankGenSecond k h))) ∧
    ∀ e, IsOrdDet (P.secondPencil (GenSecond k F h) (rankGenSecond k h)) e →
      IsOrdDet (P.secondPencil (GenSecond K F h) (rankGenSecond K h)) e := by
  rw [secondPencil_genExt]
  exact ⟨SkewFields.isUnit_map_iff _ _, fun e he => by rw [extendL_eq_mapL]; exact he.mapL⟩

end Gen

end CostChange

end Counting
