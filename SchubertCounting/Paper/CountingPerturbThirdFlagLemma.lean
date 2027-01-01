module

public import SchubertCounting.Paper.CountingPerturbThirdFlagReg
public import SchubertCounting.Paper.CountingPerturbTaylorBlock

/-! # The bound on the prefix fractions for observed blocks: Gauss values

Let `g(B)` be a lower target with strictly Monge values perturbed by polynomial blocks `B`
(integral, constant term `I_h`, conjugated by `u` when their arguments are), and
`𝓗 = U⁻¹ (X ⊗ I_h)` the representative of the third flag. Suppose all prefix fractions `f_{ℓ,I}`
have integral Taylor coefficients. Then for every observation `O` whose pivot square is invertible
at `b = 0` and whose block at `b = 0` is `o I_h` with `o ≠ 0`, the determinant of `O(𝓗)` over
`K(b)` has Gauss value `h ν(o)` (`gaussValFrac_det_obsF`) and the entries of `o⁻¹ O(𝓗)` are Gauss
integral (`gaussValFrac_obsF_nonneg`).

Consider a block observed in a prefix solve. Its scalar value at the center is nonzero. Up to
sign, its determinant is the ratio of the prefix determinant obtained by exchanging a single pivot
row for the observed row to the original pivot determinant. After normalization by the scalar
center the determinant is thus a quotient of two prefix fractions, hence a Gauss unit. The block
is equivariant under simultaneous conjugation, so the determinant formula for equivariant rational
matrices makes every entry of the relative block Gauss integral. By the adjugate formula its
entries have polynomial denominators that are products of normalized corner determinants and
prefix numerators. Clearing them shows that the entry numerators are integral, so the Taylor
coefficients are integral as well.

The computation is carried out over `RegRing σ K` (`regTarget`), whose Taylor expansion is the
power series construction and whose rational function is the construction over `K(b)`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {K Γ₀ J : Type*} [Field K] [Algebra ℂ K] [LinearOrderedAddCommGroupWithTop Γ₀]
  [Fintype J] {v : AddValuation K Γ₀} {n h : ℕ}

section Setup

variable {T : Matrix (Fin n) (Fin n) K}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)}

omit [Algebra ℂ K] in
/-- Prefix determinants over `RegRing` expand to those over power series. -/
theorem toSeries_prefixDet_reg (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n) :
    toSeries (prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I) =
      prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I := by
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  rw [prefixDet, RingHom.map_det, ← regTarget_map_toSeries, ← regScalar_map_toSeries,
    ← reprH_map _ hfA]
  rfl

omit [Algebra ℂ K] in
/-- The pivot square over `RegRing` is invertible when it is at `b = 0`. -/
theorem isUnit_prefixSquare_reg (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n)
    (hsq : constantCoeff
      (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I) ≠ 0) :
    IsUnit (prefixDet (reprH (regTarget T Bp) (regScalar Xs)) hℓ I) ∧
      IsUnit (prefixSquare (reprH (regTarget T Bp) (regScalar Xs)) ℓ hℓ I) := by
  have hu := isUnit_of_constantCoeff_toSeries
    (by rw [toSeries_prefixDet_reg hT hBi hB0]; exact hsq)
  exact ⟨hu, isUnit_of_det_flatBlk _ hu⟩

omit [Algebra ℂ K] in
/-- **The determinant of an observed block over `K(b)`** has Gauss value `h ν(o)`, `o I_h` its
value at `b = 0` (a quotient of two prefix fractions). -/
theorem gaussValFrac_det_obsF (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1) (Xs : Matrix (Fin n) (Fin n) K)
    (hpre : ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I) ≠ 0 →
      C (constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I))⁻¹ *
        prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I ∈
          intSeries v (J × Fin h × Fin h))
    (O : ObsData n)
    (hsq : constantCoeff
      (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) O.hl O.R) ≠ 0)
    {o : K} (ho : o ≠ 0)
    (hobs0 : (obsH O (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)).map constantCoeff = o • 1) :
    gaussValFrac _ v (obsH O (ratTarget T Bp) (Xs.map (scalarBlkF (J := J)))).det = h • v o := by
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  set gS := pertTarget T (coeBlk Bp)
  set XS : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h)
    (MvPowerSeries (J × Fin h × Fin h) K)) := Xs.map scalarBlk
  set HA := reprH (regTarget T Bp) (regScalar Xs)
  have hpd := toSeries_prefixDet_reg hT hBi hB0 Xs (ℓ := O.l) O.hl
  obtain ⟨-, hsqU⟩ := isUnit_prefixSquare_reg hT hBi hB0 Xs O.hl O.R hsq
  have hoS : (obsH O (regTarget T Bp) (regScalar Xs)).map toSeries = obsH O gS XS := by
    have := obsH_map toSeries.mapMatrix O hfA hsqU
    rw [regTarget_map_toSeries, regScalar_map_toSeries] at this
    exact this
  have hoF : (obsH O (regTarget T Bp) (regScalar Xs)).map toFrac =
      obsH O (ratTarget T Bp) (Xs.map (scalarBlkF (J := J))) := by
    have := obsH_map toFrac.mapMatrix O hfA hsqU
    rw [regTarget_map_toFrac, regScalar_map_toFrac] at this
    exact this
  set R' := Function.update O.R O.col O.row
  have hdetA : (obsH O (regTarget T Bp) (regScalar Xs)).det * prefixDet HA O.hl O.R =
      prefixDet HA O.hl R' := det_observation_mul HA O hsqU
  have hdet0 : constantCoeff (toSeries (obsH O (regTarget T Bp) (regScalar Xs)).det) = o ^ h := by
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hoS,
      hobs0, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hΔ'0 : constantCoeff (prefixDet (reprH gS XS) O.hl R') =
      o ^ h * constantCoeff (prefixDet (reprH gS XS) O.hl O.R) := by
    rw [← hpd, ← hdetA, map_mul, map_mul, hdet0, hpd]
  have hΔ'ne : constantCoeff (prefixDet (reprH gS XS) O.hl R') ≠ 0 := by
    rw [hΔ'0]
    exact mul_ne_zero (pow_ne_zero _ ho) hsq
  have hval : ∀ I : Fin O.l → Fin n, constantCoeff (prefixDet (reprH gS XS) O.hl I) ≠ 0 →
      gaussValFrac _ v (toFrac (prefixDet HA O.hl I)) =
        v (constantCoeff (prefixDet (reprH gS XS) O.hl I)) := by
    intro I hI
    have hint := hpre O.l O.hl I hI
    rw [← hpd] at hI hint
    obtain ⟨-, N, D, hD0, hDi, hND⟩ := exists_prefix_norm hT hBi hB0 hfA Xs O.hl I hI hint
    rw [gaussValFrac_toFrac_eq hI hDi hD0 hND hint rfl, hpd]
  have hdetF : (obsH O (ratTarget T Bp) (Xs.map (scalarBlkF (J := J)))).det *
      toFrac (prefixDet HA O.hl O.R) = toFrac (prefixDet HA O.hl R') := by
    rw [← hoF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, hdetA]
  have e := congrArg (gaussValFrac _ v) hdetF
  rw [AddValuation.map_mul, hval O.R hsq, hval R' hΔ'ne, hΔ'0, AddValuation.map_mul,
    AddValuation.map_pow] at e
  exact add_right_cancel_of_ne_top (by rw [ne_eq, AddValuation.top_iff]; exact hsq) e

/-- **Entries of the relative observed block over `K(b)` are Gauss integral**. -/
theorem gaussValFrac_obsF_nonneg (hv : ComplexResidue v) [NeZero h] (hT : IsMongeTarget v T)
    (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    (hBc : ∀ (u : (Matrix (Fin h) (Fin h) K)ˣ) r c, (Bp r c).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * Bp r c *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C)
    (Xs : Matrix (Fin n) (Fin n) K)
    (hpre : ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I) ≠ 0 →
      C (constantCoeff (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I))⁻¹ *
        prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) hℓ I ∈
          intSeries v (J × Fin h × Fin h))
    (O : ObsData n)
    (hsq : constantCoeff
      (prefixDet (reprH (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)) O.hl O.R) ≠ 0)
    {o : K} (ho : o ≠ 0)
    (hobs0 : (obsH O (pertTarget T (coeBlk Bp)) (Xs.map scalarBlk)).map constantCoeff = o • 1)
    (i l : Fin h) :
    0 ≤ gaussValFrac _ v ((algebraMap K (FractionRing (MvPolynomial (J × Fin h × Fin h) K)) o⁻¹ •
      obsH O (ratTarget T Bp) (Xs.map (scalarBlkF (J := J)))) i l) := by
  obtain ⟨UA, τA, VA, hfA⟩ := exists_factor_reg hT hBi hB0
  obtain ⟨-, hsqU⟩ := isUnit_prefixSquare_reg hT hBi hB0 Xs O.hl O.R hsq
  have hfF := hfA.map toFrac.mapMatrix
  rw [regTarget_map_toFrac] at hfF
  have hsqF : IsUnit (prefixSquare (reprH (ratTarget T Bp) (Xs.map (scalarBlkF (J := J))))
      O.l O.hl O.R) := by
    have := isUnit_prefixSquare_map toFrac.mapMatrix hsqU
    rw [reprH_map _ hfA, regTarget_map_toFrac, regScalar_map_toFrac] at this
    exact this
  have hvo : v o ≠ ⊤ := by
    rw [ne_eq, AddValuation.top_iff]
    exact ho
  refine gaussValFrac_nonneg_of_equivariant hv _ (fun u =>
    (isConjEquivariant_obsH _ O hfF hsqF (map_ratTarget _ T (hBc _))
      (map_scalarBlkF _ Xs)).const_smul _) ?_ i l
  rw [Matrix.det_smul, AddValuation.map_mul, AddValuation.map_pow,
    gaussValFrac_algebraMap_const, gaussValFrac_det_obsF hT hBi hB0 Xs hpre O hsq ho hobs0,
    Fintype.card_fin, AddValuation.map_inv, ← nsmul_add, add_comm,
    LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top hvo, nsmul_zero]

end Setup

end Counting
