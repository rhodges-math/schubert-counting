module

public import SchubertCounting.Paper.CountingProbePairBlocksRealMap
public import SchubertCounting.Paper.CountingProbePairBlocksSetup
public import SchubertCounting.Paper.CountingGenRealField

/-! # The algebra `E ∋ Y_j` of Lemma 8.29: Proposition 5.31 with no scalars

Let `h = m + 1`. Proposition 5.31(i) with the scalar tuple empty and the generic matrices
`𝖸_1, …, 𝖸_{m_G}` gives the division algebra `E = realAlg K m T`, `T = GVar m ∅ (Fin m_G)`, inside
`Mat_h(Ω)`, `Ω = CycField K m T`, containing the images `realZ j` of the `𝖸_j`.

* `yPoly`: `K[𝖸] → Ω`, the embedding of Proposition 5.31(i) on polynomials in the entries of `𝖸`.
* `realToGen`: `K(𝖷, 𝖸) → Ω(𝖷)`, keeping the entries of `𝖷` independent and sending `𝖸_j` to
  `realZ j`; it is well defined since `K[𝖷, 𝖸] = K[𝖸][𝖷] → Ω[𝖷]` is injective.
* `realYAlgebra K m_F m_G m : YAlgebra K m_F m_G (m + 1)`, the input `R` of Lemma 8.29.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix CyclicText GenReal MvPolynomial

noncomputable section

variable (K : Type) [Field K] (mF mG m : ℕ)

local notation "T" => GVar m Empty (Fin mG)
local notation "ΩY" => CycField K m (GVar m Empty (Fin mG))
local notation "U" => FoldedPassiveVar mF (m + 1)
local notation "V" => FoldedPassiveVar mG (m + 1)

/-- The embedding of Proposition 5.31(i) on polynomials in the entries of `𝖸`. -/
def yPoly : MvPolynomial V K →+* ΩY :=
  (realPoly K m Empty (Fin mG)).comp (rename (Sum.inr : V → GVar m Empty (Fin mG))).toRingHom

/-- `yPoly` is injective (Proposition 5.31(i)). -/
theorem yPoly_injective : Function.Injective (yPoly K mG m) :=
  (realPoly_injective K m Empty (Fin mG)).comp (rename_injective _ Sum.inr_injective)

/-- `K[𝖷, 𝖸] → Ω(𝖷)`: the entries of `𝖷` stay independent and `𝖸_j ↦ realZ j`. -/
def realGenPoly : MvPolynomial (TensorVars (Fin mF) (Fin mG) (m + 1) (m + 1)) K →+*
    RationalVarField ΩY U :=
  (algebraMap (MvPolynomial U ΩY) (RationalVarField ΩY U)).comp
    ((MvPolynomial.map (yPoly K mG m)).comp (sumRingEquiv K U V).toRingHom)

/-- `realGenPoly` is injective. -/
theorem genPoly_injective : Function.Injective (realGenPoly K mF mG m) :=
  (IsFractionRing.injective (MvPolynomial U ΩY) (RationalVarField ΩY U)).comp
    ((map_injective _ (yPoly_injective K mG m)).comp (sumRingEquiv K U V).injective)

/-- **The embedding `K(𝖷, 𝖸) → Ω(𝖷)`** of the field of Theorem 6.12. -/
def realToGen : TensorGenField K (Fin mF) (Fin mG) (m + 1) (m + 1) →+* RationalVarField ΩY U :=
  IsFractionRing.lift (genPoly_injective K mF mG m)

private theorem realToGen_poly (p : MvPolynomial (TensorVars (Fin mF) (Fin mG) (m + 1) (m + 1)) K) :
    realToGen K mF mG m (algebraMap _ _ p) = realGenPoly K mF mG m p :=
  IsFractionRing.lift_algebraMap _ _

/-- `realToGen` is the identity on `K`. -/
theorem realToGen_const (x : K) :
    realToGen K mF mG m (algebraMap K _ x) = algebraMap ΩY _ (algebraMap K ΩY x) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (TensorVars (Fin mF) (Fin mG) (m + 1)
    (m + 1)) K), MvPolynomial.algebraMap_eq, realToGen_poly, realGenPoly, RingHom.comp_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, sumRingEquiv_C,
    map_C, IsScalarTower.algebraMap_apply ΩY (MvPolynomial U ΩY),
    MvPolynomial.algebraMap_eq]
  congr 2
  rw [yPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, realPoly_C]

/-- `realToGen` sends `𝖷_i` to the generic matrix `𝖷_i` over `Ω`. -/
theorem realToGen_first (i : Fin mF) :
    (tensorGenericFirst K mF mG (m + 1) (m + 1) i).map (realToGen K mF mG m) =
      genMatrix ΩY mF (m + 1) i := by
  ext p q
  rw [Matrix.map_apply, tensorGenericFirst, Matrix.map_apply, tensorPolyFirst, realToGen_poly,
    realGenPoly, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, sumRingEquiv_X_inl, map_X]
  rfl

/-- `realToGen` sends `𝖸_j` to `Y_j = realZ j ∈ E ⊆ Mat_h(Ω)`. -/
theorem realToGen_second (j : Fin mG) :
    (tensorGenericSecond K mF mG (m + 1) (m + 1) j).map (realToGen K mF mG m) =
      (realIota K m T (realZ K m Empty (Fin mG) j)).map
        (algebraMap ΩY (RationalVarField ΩY U)) := by
  ext p c
  rw [Matrix.map_apply, tensorGenericSecond, Matrix.map_apply, tensorPolySecond, realToGen_poly,
    realGenPoly, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, sumRingEquiv_X_inr, map_C, Matrix.map_apply,
    IsScalarTower.algebraMap_apply ΩY (MvPolynomial U ΩY), MvPolynomial.algebraMap_eq]
  congr 2
  have h := congrFun (congrFun (genZ_map K m Empty (Fin mG) j) p) c
  rw [Matrix.map_apply, genZ, realEmb_algebraMap] at h
  rw [yPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, h]
  rfl

/-- **The algebra `E` of Lemma 8.29** (Proposition 5.31(i) with the scalar tuple empty, at
`h = m + 1`): `E = realAlg K m T ⊆ Mat_h(Ω)` containing `Y_j = realZ j`, with the embedding
`K(𝖷, 𝖸) → Ω(𝖷)` carrying `𝖷_i` to independent generic matrices and `𝖸_j` to `Y_j`. -/
def realYAlgebra : YAlgebra K mF mG (m + 1) where
  E := realAlg K m T
  divE := inferInstance
  algE := realConstAlgebra K m T
  Ω := ΩY
  fieldΩ := inferInstance
  split := realIota K m T
  const := algebraMap K ΩY
  split_const x := realIota_realConst K m T x
  Y j := realZ K m Empty (Fin mG) j
  toGen := realToGen K mF mG m
  toGen_const x := realToGen_const K mF mG m x
  toGen_first i := realToGen_first K mF mG m i
  toGen_second j := realToGen_second K mF mG m j

end

end Counting.ProbePair
