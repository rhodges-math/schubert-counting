module

public import SchubertCounting.Paper.CountingCyclicRationalGauss

/-! # Split Gauss values in an arbitrary ordered value group

The comparison between the split entries of a central fraction and its Gauss value
(`Counting.GaussSeries.splitCentralFraction_gauss`) holds for central costs in any totally
ordered abelian group `Γ`, not only in `ℝ`.

* `zeroValuation`: the valuation of a field which is trivial on nonzero elements.
* `commSeries`: ordinary rational functions in the refined series field.
* `commSeries_gauss`: its projected leading value is the ordinary Gauss value.
* `splitFraction_series`: splitting commutes with the series realizations.
* `splitFraction_gauss`: the entry minimum and determinant formulas at costs in `Γ`.
-/

@[expose] public section

namespace Counting.GenText

open SkewFields MNSeries MvPolynomial Multiplicative nonZeroDivisors Matrix
open CentralMultivar GaussSeries

noncomputable section

variable {K Γ ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The additive valuation of a field with values in `Γ` which assigns zero to every
nonzero element. -/
def zeroValuation : AddValuation K (WithTop Γ) :=
  AddValuation.of (fun a : K =>
    open scoped Classical in
    if a = 0 then ⊤ else 0)
    (by simp)
    (by simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · subst x
        simp
      by_cases hy : y = 0
      · subst y
        simp
      simp only [ite_eq_right hx, ite_eq_right hy, min_self]
      split_ifs <;> simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp [hx, hy, mul_ne_zero hx hy])

/-- The value of a nonzero element in the trivial valuation is zero. -/
@[simp] theorem zeroValuation_of_ne {a : K} (ha : a ≠ 0) :
    (zeroValuation a : WithTop Γ) = 0 := by
  classical
  change (if a = 0 then (⊤ : WithTop Γ) else 0) = 0
  simp [ha]

/-- At `Γ = ℝ` the trivial valuation is `zeroConstantValuation`. -/
theorem zeroValuation_real : (zeroValuation : AddValuation K (WithTop ℝ)) = zeroConstantValuation :=
  AddValuation.ext fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · rw [zeroValuation_of_ne ha, GaussSeries.zeroConstantValuation_of_ne ha]

variable [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]

local notation "G" => GaussRefinedGroup Γ ι
local notation "E" => (ι →₀ ℕ)
local notation "S" => MNSeries (Multiplicative G) K

omit [Fintype ι] in
/-- Nonzero divisors of the polynomial ring become units in the refined ordered series. -/
theorem commPolynomial_units (w : E →+ Γ) (q : (MvPolynomial ι K)⁰) :
    IsUnit (centralMonoidAlgebraSeries (gaussRefinement w) (q : MvPolynomial ι K)) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
    (centralPolynomial_injective _ (gaussRefinement_injective w))).mpr
      (nonZeroDivisors.coe_ne_zero q))

/-- Ordinary rational functions in the refined ordered series field, at costs in `Γ`. -/
def commSeries (w : E →+ Γ) : FractionRing (MvPolynomial ι K) →+* S :=
  IsLocalization.lift (M := (MvPolynomial ι K)⁰) (commPolynomial_units w)

omit [Fintype ι] in
/-- On polynomials the embedding is the series of the polynomial. -/
@[simp] theorem commSeries_algebraMap (w : E →+ Γ) (p : MvPolynomial ι K) :
    commSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) p) =
      centralMonoidAlgebraSeries (gaussRefinement w) p :=
  IsLocalization.lift_eq _ _

omit [Fintype ι] in
/-- The embedding of rational functions into the series field is injective. -/
theorem commSeries_injective (w : E →+ Γ) : Function.Injective (commSeries (K := K) w) :=
  (commSeries w).injective

omit [Fintype ι] in
private theorem commPolynomial_gauss (w : E →+ Γ) (p : MvPolynomial ι K) :
    (leadingVal.map projectGauss rfl : AddValuation S (WithTop Γ))
      (centralMonoidAlgebraSeries (gaussRefinement w) p) =
          weightedGauss zeroValuation w p := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨d, hd, hRef, hMin⟩ := exists_gauss_minimum p.support (support_nonempty.mpr hp) w
  change projectGauss (leadingVal (centralMonoidAlgebraSeries (gaussRefinement w) p)) = _
  rw [leadingVal_centralPolynomial _ (gaussRefinement_injective w) p hd hRef]
  change (↑(w d) : WithTop Γ) = weightedGauss zeroValuation w p
  apply le_antisymm
  · apply (le_weightedGauss_iff _ _).mpr
    intro m
    by_cases hm : m ∈ p.support
    · rw [weightedTerm, zeroValuation_of_ne (mem_support_iff.mp hm), zero_add]
      exact WithTop.coe_le_coe.mpr (hMin m hm)
    · simp [weightedTerm, notMem_support_iff.mp hm]
  · have he := weightedGauss_le_term (zeroValuation (Γ := Γ)) w p d
    rwa [weightedTerm, zeroValuation_of_ne (mem_support_iff.mp hd), zero_add] at he

/-- The projected leading value of the series of a rational function is its Gauss value. -/
theorem commSeries_gauss (w : E →+ Γ) (x : FractionRing (MvPolynomial ι K)) :
    (leadingVal.map projectGauss rfl : AddValuation S (WithTop Γ)) (commSeries w x) =
      weightedGaussFrac zeroValuation w x := by
  obtain ⟨p, q, hpq⟩ := IsLocalization.exists_mk'_eq (MvPolynomial ι K)⁰ x
  let ν : AddValuation S (WithTop Γ) := leadingVal.map projectGauss rfl
  have hq := IsLocalization.mk'_spec (FractionRing (MvPolynomial ι K)) p q
  have he : ν (commSeries w x) =
      ν (commSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) p)) -
        ν (commSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) q.1)) := by
    have hq' := congrArg (commSeries w) hq
    rw [hpq, map_mul] at hq'
    have hq₀ : commSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) q.1) ≠ 0 :=
      (map_ne_zero_iff _ (commSeries_injective w)).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero q))
    have hmul : commSeries w x =
        commSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) p) *
          (commSeries w (algebraMap _ (FractionRing (MvPolynomial ι K)) q.1))⁻¹ := by
      rw [← hq', mul_assoc, mul_inv_cancel₀ hq₀, mul_one]
    conv_lhs => rw [hmul]
    rw [ν.map_mul, ν.map_inv, sub_eq_add_neg]
  rw [he, commSeries_algebraMap, commSeries_algebraMap, ← hpq, weightedGaussFrac_mk']
  exact congrArg₂ (· - ·) (commPolynomial_gauss w p) (commPolynomial_gauss w q.1)

section Split

variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "P" => MvPolynomial ι F
local notation "RF" => FractionRing (MvPolynomial ι F)
local notation "SF" => MNSeries (Multiplicative G) F

private theorem splitPolynomial_series (φ : D →+* Matrix c c F) (w : E →+ Γ)
    (p : Polys D ι) :
    (splitCentralPolynomial φ p).map (commSeries w) =
      splitSeriesHom φ (fractionSeries w (ofPoly p)) := by
  rw [fractionSeries_ofPoly]
  let f := (commSeries (K := F) w).mapMatrix.comp (splitCentralPolynomial φ)
  let g := (splitSeriesHom φ).comp (centralMonoidAlgebraSeries (gaussRefinement w))
  change f p = g p
  classical
  have hp : ∑ e ∈ p.coeff.support, AddMonoidAlgebra.single e (p.coeff e) = p :=
    AddMonoidAlgebra.sum_coeff_single p
  rw [← hp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => Matrix.ext fun i j => ?_
  change commSeries w (algebraMap P RF
      (OrderPrice.splitTensorPolynomial
        (AddMonoidAlgebra.mapRingHom (ι →₀ ℕ) φ (AddMonoidAlgebra.single e (p.coeff e))) i j)) =
    splitSeriesHom φ (centralMonoidAlgebraSeries (gaussRefinement w)
      (AddMonoidAlgebra.single e (p.coeff e))) i j
  rw [AddMonoidAlgebra.mapRingHom_single, OrderPrice.splitTensorPolynomial_single,
    commSeries_algebraMap]
  change centralMonoidAlgebraSeries (gaussRefinement w)
      (AddMonoidAlgebra.single e (φ (p.coeff e) i j)) = _
  rw [centralMonoidAlgebraSeries_single, centralMonoidAlgebraSeries_single]
  apply MNSeries.ext
  funext a
  simp only [coeff_splitSeriesHom, MNSeries.coeff_single]
  split_ifs <;> simp

/-- Splitting a central fraction and realizing its entries as refined series (costs in `Γ`)
agrees with splitting its series realization. -/
theorem splitFraction_series (φ : D →+* Matrix c c F) (w : E →+ Γ) (x : Frac D ι) :
    (splitCentralFraction φ x).map (commSeries w) =
        splitSeriesHom φ (fractionSeries w x) := by
  obtain ⟨p, q, hq, hx⟩ := exists_clear_left x
  let f := (commSeries (K := F) w).mapMatrix.comp (splitCentralFraction φ)
  let g := (splitSeriesHom φ).comp (fractionSeries (D := D) w)
  change f x = g x
  have he (r : Polys D ι) : f (ofPoly r) = g (ofPoly r) := by
    change (splitCentralFraction φ (ofPoly r)).map (commSeries w) = _
    rw [splitCentralFraction_ofPoly, splitPolynomial_series]
    rfl
  have hu : IsUnit (f (ofPoly q)) :=
    ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ ofPoly_injective).mpr hq)).map
      (splitCentralFraction φ)).map (commSeries (K := F) w).mapMatrix
  apply hu.mul_left_cancel
  rw [← map_mul, hx, he p, he q, ← map_mul, hx]

/-- For a division ring `D` with an injective ring map `φ` into matrices over a field and central
costs `w` in a totally ordered abelian group `Γ`, the Gauss value of `x ∈ D(z)` is the least
Gauss value of the entries of its split image, and the determinant of that image has the Gauss
value times the matrix size. -/
theorem splitFraction_gauss [Nonempty c] (φ : D →+* Matrix c c F) (hφ : Function.Injective φ)
    (w : E →+ Γ) (x : Frac D ι) :
    let ν := weightedGaussFrac zeroValuation w
    let M := splitCentralFraction φ x
    (Finset.univ.inf fun ij : c × c => ν (M ij.1 ij.2)) = fractionGaussValue w x ∧
      ν M.det = Fintype.card c • fractionGaussValue w x := by
  let ν : AddValuation RF (WithTop Γ) := weightedGaussFrac zeroValuation w
  let M := splitCentralFraction φ x
  let y := fractionSeries w x
  let e := commSeries (K := F) w
  have hM := splitFraction_series φ w x
  have hv (i j : c) :
      ν (M i j) = projectGauss (leadingVal (splitSeriesHom φ y i j)) := by
    rw [← commSeries_gauss]
    exact congrArg (fun C : Matrix c c SF => projectGauss (leadingVal (C i j))) hM
  let _ : CommRing SF := { (inferInstance : Ring SF) with mul_comm := MNSeries.mul_comm_of_comm }
  have hdet : e M.det = centralSeriesDet (splitSeriesHom φ y) := by
    rw [RingHom.map_det]
    change centralSeriesDet (M.map e) = _
    rw [hM]
  by_cases hx : x = 0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := c)))
    simp [hx, Matrix.det_zero, hm, succ_nsmul]
  · have hy : y ≠ 0 := map_ne_zero _ |>.mpr hx
    obtain ⟨i, j, hij⟩ := exists_splitSeriesHom_leadingVal_eq φ hφ hy
    refine ⟨le_antisymm ?_ ?_, ?_⟩
    · exact (Finset.inf_le (Finset.mem_univ (i, j))).trans_eq
        ((hv i j).trans (congrArg projectGauss hij))
    · exact Finset.le_inf fun ij _ =>
        (projectGauss.monotone' (leadingVal_le_splitSeriesHom φ y ij.1 ij.2)).trans_eq
          (hv ij.1 ij.2).symm
    · change ν M.det = Fintype.card c • projectGauss (leadingVal y)
      rw [← commSeries_gauss]
      change projectGauss (leadingVal (e M.det)) = _
      rw [hdet, leadingVal_splitSeries_det φ hy, map_nsmul]

end Split

end

end Counting.GenText
