module

public import SchubertCounting.Paper.CountingPerturbTaylorReg
public import SchubertCounting.Paper.CountingPerturbFactorConj
public import SchubertCounting.Paper.CountingPerturbThirdFlagFrac

/-! # The perturbed target over rational functions regular at `0`

The perturbed target `g_{rc} B_{rc}`, with polynomial blocks `B`, has entries in the
ring `RegRing σ K` of rational functions regular at `0` (`regTarget`). Its Taylor expansion is
`pertTarget g (coeBlk B)` (`regTarget_map_toSeries`) and its rational function is `ratTarget g B`
(`regTarget_map_toFrac`). Its corner determinants are units of `RegRing σ K`, since their
Taylor expansions have nonzero constant terms (by the block matching rule;
`isUnit_cornerDet_reg`), so (4.3) holds already over `RegRing σ K` (`exists_factor_reg`), and the
third flag, its prefix determinants and its observations can be computed there and then read
either as Taylor series or as rational functions.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

/-- An element of `RegRing σ K` whose Taylor expansion has nonzero constant term is a unit. -/
theorem isUnit_of_constantCoeff_toSeries {x : RegRing σ K}
    (hx : constantCoeff (toSeries x) ≠ 0) : IsUnit x := by
  obtain ⟨⟨N, D⟩, rfl⟩ := IsLocalization.mk'_surjective (regSub σ K) x
  have hs := IsLocalization.mk'_spec (RegRing σ K) N D
  have e := congrArg (fun y => constantCoeff (toSeries y)) hs
  simp only [map_mul, toSeries_algebraMap, constCoeff_coe_poly] at e
  have hN : N ∈ regSub σ K := by
    rw [mem_regSub, ← e]
    exact mul_ne_zero hx (mem_regSub.1 D.2)
  have hu : IsUnit (IsLocalization.mk' (RegRing σ K) N D *
      algebraMap (MvPolynomial σ K) (RegRing σ K) (D : MvPolynomial σ K)) := by
    rw [hs]
    exact IsLocalization.map_units (RegRing σ K) ⟨N, hN⟩
  exact isUnit_of_mul_isUnit_left hu

/-- Ring homomorphisms commute with corner determinants. -/
theorem map_cornerDet {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (g : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (k : ℕ) (hk : k ≤ n) :
    f (cornerDet g k hk) = cornerDet (g.map f.mapMatrix) k hk := by
  rw [cornerDet, RingHom.map_det]
  rfl

/-- **The perturbed target over `RegRing σ K`**: block `(r, c)` is `g_{rc} B_{rc}`. -/
noncomputable def regTarget (T : Matrix (Fin n) (Fin n) K)
    (Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (RegRing σ K)) :=
  fun r c => algebraMap (MvPolynomial σ K) (RegRing σ K) (MvPolynomial.C (T r c)) •
    (Bp r c).map (algebraMap (MvPolynomial σ K) (RegRing σ K))

/-- The Taylor expansion of `regTarget` is the perturbed target `g_{rc} B_{rc}`. -/
theorem regTarget_map_toSeries (T : Matrix (Fin n) (Fin n) K)
    (Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)) :
    (regTarget T Bp).map toSeries.mapMatrix = pertTarget T (coeBlk Bp) := by
  ext r c a b
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply, regTarget, pertTarget, coeBlk,
    Matrix.smul_apply, smul_eq_mul, map_mul, toSeries_algebraMap, MvPolynomial.coe_C]

/-- The rational function of `regTarget` is `ratTarget`. -/
theorem regTarget_map_toFrac {J : Type*} (T : Matrix (Fin n) (Fin n) K)
    (Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)) :
    (regTarget T Bp).map toFrac.mapMatrix = ratTarget T Bp := by
  ext r c a b
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply, regTarget, ratTarget,
    Matrix.smul_apply, smul_eq_mul, map_mul, toFrac_algebraMap]
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (J × Fin h × Fin h) K),
    MvPolynomial.algebraMap_eq]

/-- The scalar matrix `X ⊗ I_h` over `RegRing σ K`. -/
noncomputable def regScalar (Xs : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (RegRing σ K)) :=
  Xs.map fun x => algebraMap (MvPolynomial σ K) (RegRing σ K) (MvPolynomial.C x) • 1

/-- The Taylor expansion of `X ⊗ I_h` is the scalar block matrix of `X`. -/
theorem regScalar_map_toSeries (Xs : Matrix (Fin n) (Fin n) K) :
    (regScalar (h := h) (σ := σ) Xs).map toSeries.mapMatrix = Xs.map scalarBlk := by
  ext r c a b
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply, regScalar, scalarBlk,
    Matrix.smul_apply, smul_eq_mul, map_mul, toSeries_algebraMap, MvPolynomial.coe_C,
    Matrix.one_apply]
  split_ifs <;> simp

/-- The rational function of `X ⊗ I_h` is the scalar block matrix of `X`. -/
theorem regScalar_map_toFrac {J : Type*} (Xs : Matrix (Fin n) (Fin n) K) :
    (regScalar (h := h) (σ := J × Fin h × Fin h) Xs).map toFrac.mapMatrix =
      Xs.map (scalarBlkF (J := J)) := by
  ext r c a b
  simp only [Matrix.map_apply, RingHom.mapMatrix_apply, regScalar, scalarBlkF,
    Matrix.smul_apply, smul_eq_mul, map_mul, toFrac_algebraMap, Matrix.one_apply]
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (J × Fin h × Fin h) K),
    MvPolynomial.algebraMap_eq]
  split_ifs <;> simp

variable [Fintype σ] {T : Matrix (Fin n) (Fin n) K}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial σ K)}

/-- **The corner determinants of `regTarget` are units**. -/
theorem isUnit_cornerDet_reg (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (k : ℕ) (hk : k ≤ n) :
    IsUnit (cornerDet (regTarget T Bp) k hk) := by
  refine isUnit_of_constantCoeff_toSeries ?_
  rw [map_cornerDet, regTarget_map_toSeries]
  exact (normCorner_mem hT hBi hB0 k hk).1

/-- **(4.3) over `RegRing σ K`.** -/
theorem exists_factor_reg (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) :
    ∃ U τ V, IsFactor (regTarget T Bp) U τ V :=
  exists_blockFactor _ fun k hk =>
    isUnit_of_det_flatBlk _ (isUnit_cornerDet_reg hT hBi hB0 k hk)

end Counting
