module

public import SchubertCounting.Paper.CountingCentralMultivarGauss
public import SchubertCounting.Paper.CountingRankOrdSeries

/-! # Specializing central variables to one Laurent parameter

Each central variable receives its own independent leading coefficient. Terms with
the same Laurent power retain distinct monomials in those coefficients.
-/

@[expose] public section

namespace Counting.OrderPrice

open CentralMultivar Finset GaussSeries Matrix Multiplicative SkewFields

variable {D ι : Type*} [DivisionRing D] [Fintype ι]

/-- A matrix is invertible exactly when its image in the larger division ring is invertible. -/
theorem isUnit_matrix_map_divisionRing {F t : Type*} [DivisionRing F] [Fintype t] [DecidableEq t]
    (φ : D →+* F) (A : Matrix t t D) : IsUnit (φ.mapMatrix A) ↔ IsUnit A := by
  refine ⟨fun h => ?_, fun h => h.map φ.mapMatrix⟩
  rw [isUnit_iff_mulVec_eq_zero] at h ⊢
  intro v hv
  have hZero : (φ.mapMatrix A) *ᵥ (φ ∘ v) = 0 := by
    funext i
    rw [RingHom.mapMatrix_apply, ← RingHom.map_mulVec, hv, Pi.zero_apply, map_zero, Pi.zero_apply]
  funext i
  exact φ.injective ((congrFun (h _ hZero) i).trans (map_zero φ).symm)

local notation "E" => (ι →₀ ℕ)
local notation "K" => (Frac D ι)

/-- Include the original coefficient ring in the independent central coefficient field. -/
noncomputable def constantFraction : D →+* K :=
  ofPoly.comp AddMonoidAlgebra.singleZeroRingHom

/-- The monomial representing an independent central leading unit. -/
noncomputable def independentMonomial (e : E) : K :=
  ofPoly (AddMonoidAlgebra.single e 1)

/-- The Laurent monomial of order `w e` with the independent monomial of `e` as
coefficient, as a monoid homomorphism. -/
noncomputable def weightedMonomial (w : E →+ ℤ) : Multiplicative E →* Laur K where
  toFun e := MNSeries.single (ofAdd (w e.toAdd)) (independentMonomial e.toAdd)
  map_one' := by
    change MNSeries.single (ofAdd (w 0)) (ofPoly (AddMonoidAlgebra.single 0 1)) = _
    rw [map_zero, ← AddMonoidAlgebra.one_def, map_one]
    rfl
  map_mul' e f := by
    change MNSeries.single (ofAdd (w (e.toAdd + f.toAdd)))
      (ofPoly (AddMonoidAlgebra.single (e.toAdd + f.toAdd) 1)) =
      MNSeries.single (ofAdd (w e.toAdd)) (ofPoly (AddMonoidAlgebra.single e.toAdd 1)) *
      MNSeries.single (ofAdd (w f.toAdd)) (ofPoly (AddMonoidAlgebra.single f.toAdd 1))
    rw [MNSeries.single_mul_single, ← map_mul ofPoly, AddMonoidAlgebra.single_mul_single,
      one_mul, map_add]
    rfl

/-- Constant coefficients commute with the weighted monomials. -/
theorem constant_commutes_monomial (w : E →+ ℤ) (x : D) (e : Multiplicative E) :
    Commute (MNSeries.C (constantFraction (ι := ι) x)) (weightedMonomial w e) := by
  change MNSeries.C (ofPoly (AddMonoidAlgebra.single 0 x)) *
    MNSeries.single (ofAdd (w e.toAdd)) (ofPoly (AddMonoidAlgebra.single e.toAdd 1)) =
    MNSeries.single (ofAdd (w e.toAdd)) (ofPoly (AddMonoidAlgebra.single e.toAdd 1)) *
      MNSeries.C (ofPoly (AddMonoidAlgebra.single 0 x))
  rw [MNSeries.C_apply, MNSeries.single_mul_single, MNSeries.single_mul_single, one_mul, mul_one,
    ← map_mul ofPoly, ← map_mul ofPoly, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, zero_add, add_zero, mul_one, one_mul]

/-- Send each central variable to its independent unit times its Laurent power. -/
noncomputable def weightedCentralPolynomial (w : E →+ ℤ) : Polys D ι →+* Laur K :=
  AddMonoidAlgebra.liftNCRingHom (MNSeries.C.comp constantFraction)
    (weightedMonomial w) (constant_commutes_monomial w)

/-- A monomial retains its coefficient and exponent vector in the Laurent coefficient. -/
theorem weightedCentralPolynomial_single (w : E →+ ℤ) (e : E) (x : D) :
    weightedCentralPolynomial w (AddMonoidAlgebra.single e x) =
      MNSeries.single (ofAdd (w e)) (ofPoly (AddMonoidAlgebra.single e x)) := by
  rw [weightedCentralPolynomial, AddMonoidAlgebra.liftNCRingHom_single]
  change MNSeries.C (ofPoly (AddMonoidAlgebra.single 0 x)) *
      MNSeries.single (ofAdd (w e)) (ofPoly (AddMonoidAlgebra.single e 1)) = _
  rw [MNSeries.C_apply, MNSeries.single_mul_single, one_mul, ← map_mul ofPoly,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- The central coefficient of a Laurent power keeps exactly the corresponding Gauss layer. -/
theorem coeffL_weightedCentralPolynomial (w : E →+ ℤ) (p : Polys D ι) (z : ℤ) :
    coeffL (weightedCentralPolynomial w p) z =
      ofPoly (∑ e ∈ p.coeff.support,
          if z = w e then AddMonoidAlgebra.single e (p.coeff e) else 0) := by
  classical
  have hp : ∑ e ∈ p.coeff.support, AddMonoidAlgebra.single e (p.coeff e) = p :=
    AddMonoidAlgebra.sum_coeff_single p
  conv_lhs => rw [← hp, map_sum, coeffL_sum]
  rw [map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [weightedCentralPolynomial_single, coeffL, MNSeries.coeff_single]
  by_cases he : z = w e
  · simp only [he, ↓reduceIte]
  · have hn : ofAdd z ≠ ofAdd (w e) := fun h => he (congrArg toAdd h)
    simp only [he, hn, ↓reduceIte, map_zero]

omit [Fintype ι] in
private theorem layer_ne_zero (w : E →+ ℤ) (p : Polys D ι) {e : E} (he : e ∈ p.coeff.support) :
    (∑ t ∈ p.coeff.support, if w e = w t then AddMonoidAlgebra.single t (p.coeff t) else 0) ≠
      (0 : Polys D ι) := by
  classical
  intro h
  let read : Polys D ι →+ D :=
    { toFun := fun q => q.coeff e, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hc := congrArg read h
  rw [map_sum, map_zero, sum_eq_single e] at hc
  · rw [ite_eq_left rfl] at hc
    change (AddMonoidAlgebra.single e (p.coeff e) : Polys D ι).coeff e = 0 at hc
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    exact (Finsupp.mem_support_iff.1 he) hc
  · intro j _ hj
    by_cases hwe : w e = w j
    · rw [ite_eq_left hwe]
      change (AddMonoidAlgebra.single j (p.coeff j) : Polys D ι).coeff e = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hj.symm]
    · rw [ite_eq_right hwe, map_zero]
  · exact fun hn => (hn he).elim

/-- The least Laurent exponent is the exact least primary cost of a supported monomial. -/
theorem ordL_weightedCentralPolynomial (w : E →+ ℤ) (p : Polys D ι)
    {e : E} (he : e ∈ p.coeff.support) (hMin : ∀ j ∈ p.coeff.support, w e ≤ w j) :
    ordL (weightedCentralPolynomial w p) = (w e : WithTop ℤ) := by
  have hn : coeffL (weightedCentralPolynomial w p) (w e) ≠ 0 := by
    rw [coeffL_weightedCentralPolynomial]
    exact (map_ne_zero_iff ofPoly ofPoly_injective).2 (layer_ne_zero w p he)
  have hlow (j : ℤ) (hj : j < w e) : coeffL (weightedCentralPolynomial w p) j = 0 := by
    rw [coeffL_weightedCentralPolynomial, sum_eq_zero, map_zero]
    intro t ht
    exact ite_eq_right (ne_of_lt (hj.trans_le (hMin t ht)))
  rw [ordL_of_ne (fun h => hn (by rw [h, coeffL_zero])), ordZ_eq hlow hn]


omit [Fintype ι] in
private theorem coeff_support_nonempty {p : Polys D ι} (hp : p ≠ 0) : p.coeff.support.Nonempty := by
  classical
  by_contra hn
  apply hp
  apply AddMonoidAlgebra.ext
  change p.coeff = 0
  exact Finsupp.support_eq_empty.1 (not_nonempty_iff_eq_empty.1 hn)

/-- The Gauss coefficient layers make the weighted polynomial homomorphism injective. -/
theorem weightedCentralPolynomial_injective (w : E →+ ℤ) :
    Function.Injective (weightedCentralPolynomial (D := D) w) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  by_contra hn
  obtain ⟨e, he, hm⟩ := exists_min_image p.coeff.support w (coeff_support_nonempty hn)
  have h := ordL_weightedCentralPolynomial w p he hm
  rw [hp] at h
  simp [ordL] at h

/-- A nonzero polynomial specializes to a unit of the Laurent series. -/
theorem weightedCentralPolynomial_isUnit (w : E →+ ℤ) (p : Polys D ι) (hp : p ≠ 0) :
    IsUnit (weightedCentralPolynomial w p) :=
  isUnit_iff_ne_zero.2 ((map_ne_zero_iff (weightedCentralPolynomial w)
    (weightedCentralPolynomial_injective w)).2 hp)

/-- Weighted specialization of central fractions into Laurent series with independent units. -/
noncomputable def weightedCentralFraction (w : E →+ ℤ) : K →+* Laur K :=
  lift (weightedCentralPolynomial w) (weightedCentralPolynomial_isUnit w)

/-- On polynomials the weighted specialization is the weighted polynomial specialization. -/
@[simp] theorem weightedCentralFraction_ofPoly (w : E →+ ℤ) (p : Polys D ι) :
    weightedCentralFraction w (ofPoly p) = weightedCentralPolynomial w p :=
  lift_ofPoly _ _ _

/-- The original coefficient ring maps to constants under weighted specialization. -/
@[simp] theorem weightedCentralFraction_constant (w : E →+ ℤ) (c : D) :
    weightedCentralFraction w (constantFraction (ι := ι) c) =
      MNSeries.C (constantFraction (ι := ι) c) := by
  change weightedCentralFraction w (ofPoly (AddMonoidAlgebra.single 0 c)) = _
  rw [weightedCentralFraction_ofPoly, weightedCentralPolynomial_single, map_zero, MNSeries.C_apply]
  rfl

/-- The central variables become their corresponding independent units times their weights. -/
theorem weightedCentralFraction_monomial (w : E →+ ℤ) (e : E) :
    weightedCentralFraction w (independentMonomial e : K) =
      piPow (w e) * MNSeries.C (independentMonomial e : K) := by
  unfold independentMonomial
  rw [weightedCentralFraction_ofPoly, weightedCentralPolynomial_single, piPow, MNSeries.C_apply,
    MNSeries.single_mul_single, mul_one, one_mul]

private theorem leadingValLaur (x : Laur K) : leadingVal x = ordL x := by
  by_cases hx : x = 0
  · rw [hx, AddValuation.map_zero]
    simp [ordL]
  · rw [leadingVal_apply_of_ne hx, ordL_of_ne hx]
    rfl

variable [LinearOrder ι] [WellFoundedLT ι]

/-- The weighted Laurent embedding preserves the primary Gauss value on every central fraction. -/
theorem ordL_weightedCentralFraction (w : E →+ ℤ) (x : K) :
    ordL (weightedCentralFraction w x) = fractionGaussValue w x := by
  classical
  by_cases hx : x = 0
  · rw [hx, map_zero, AddValuation.map_zero]
    simp [ordL]
  obtain ⟨p, q, hq, hClear⟩ := exists_clear_left x
  have hp : p ≠ 0 := by
    intro h
    rw [h, map_zero] at hClear
    exact (mul_ne_zero ((map_ne_zero_iff ofPoly ofPoly_injective).2 hq) hx) hClear
  obtain ⟨a, ha, har, haMin⟩ := exists_gauss_minimum _ (coeff_support_nonempty hp) w
  obtain ⟨b, hb, hbr, hbMin⟩ := exists_gauss_minimum _ (coeff_support_nonempty hq) w
  have hEval := congrArg (fun y : K => leadingVal (weightedCentralFraction w y)) hClear
  change leadingVal (weightedCentralFraction w (ofPoly q * x)) =
    leadingVal (weightedCentralFraction w (ofPoly p)) at hEval
  rw [map_mul, AddValuation.map_mul, weightedCentralFraction_ofPoly,
      weightedCentralFraction_ofPoly] at hEval
  simp only [leadingValLaur] at hEval
  have hxn : weightedCentralFraction w x ≠ 0 := by
    simpa only [map_zero] using (weightedCentralFraction (D := D) w).injective.ne hx
  rw [ordL_weightedCentralPolynomial w q hb hbMin, ordL_weightedCentralPolynomial w p ha haMin,
    ordL_of_ne hxn, ← WithTop.coe_add, WithTop.coe_inj] at hEval
  rw [ordL_of_ne hxn, fractionGaussValue_clear w p q hClear ha hb har hbr, WithTop.coe_inj]
  omega

end Counting.OrderPrice
