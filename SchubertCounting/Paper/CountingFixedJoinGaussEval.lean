module

public import SchubertCounting.Paper.CountingFixedJoinGrade
public import SchubertCounting.Paper.CountingLatticeValue
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Realizing the Gauss order with independent constant variables -/

@[expose] public section

namespace Counting.FixedJoin

open Finset HahnSeries Matrix MvPolynomial

variable {k σ : Type*} [Field k]

local notation "B" => FractionRing (MvPolynomial σ k)
local notation "emb" => (algebraMap (MvPolynomial σ k) B)

/-- Evaluate the indeterminates as independent constants in the coefficient field. -/
noncomputable def genericGaussEval : MvPolynomial σ (LaurentSeries k) →+* LaurentSeries B :=
  eval₂Hom (lsMap (algebraMap k B)) fun i => HahnSeries.C (emb (MvPolynomial.X i))

/-- The polynomial of coefficients at one Laurent exponent. -/
noncomputable def gaussLayer (p : MvPolynomial σ (LaurentSeries k)) (a : ℤ) : MvPolynomial σ k :=
  ∑ m ∈ p.support, MvPolynomial.monomial m ((p.coeff m).coeff a)

/-- Taking a Laurent layer commutes with taking an individual monomial coefficient. -/
theorem coeff_gaussLayer (p : MvPolynomial σ (LaurentSeries k)) (a : ℤ) (m : σ →₀ ℕ) :
    (gaussLayer p a).coeff m = (p.coeff m).coeff a := by
  classical
  rw [gaussLayer, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single_of_mem m hm]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro d _ hd
      rw [coeff_monomial, ite_eq_right (Ne.symm hd)]
  · rw [notMem_support_iff.mp hm, HahnSeries.coeff_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdm : d ≠ m := fun h => hm (h ▸ hd)
    rw [coeff_monomial, ite_eq_right (Ne.symm hdm)]

private theorem genericGaussEval_monomial (m : σ →₀ ℕ) (c : LaurentSeries k) :
    genericGaussEval (monomial m c) =
      lsMap (algebraMap k B) c * HahnSeries.C (emb (monomial m (1 : k))) := by
  rw [genericGaussEval, coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
  simp_rw [← map_pow (HahnSeries.C : B →+* LaurentSeries B), ← map_pow emb]
  rw [← map_prod (HahnSeries.C : B →+* LaurentSeries B), ← map_prod emb, monomial_eq, Finsupp.prod]
  simp

/-- The realized Laurent coefficient is the image of that coefficient's polynomial layer. -/
theorem coeff_genericGaussEval (p : MvPolynomial σ (LaurentSeries k)) (a : ℤ) :
    (genericGaussEval p).coeff a = emb (gaussLayer p a) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, HahnSeries.coeff_sum, gaussLayer, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [genericGaussEval_monomial, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, lsMap_coeff]
  have hc (x : k) : (algebraMap k B) x = emb (MvPolynomial.C x) := rfl
  rw [hc, ← map_mul, C_mul_monomial, mul_one]

/-- Independent leading constants keep the least coefficient order of a polynomial. -/
theorem addVal_genericGaussEval (p : MvPolynomial σ (LaurentSeries k)) :
    HahnSeries.addVal ℤ B (genericGaussEval p) = gaussFun (HahnSeries.addVal ℤ k) p := by
  by_cases hp : p = 0
  · rw [hp, map_zero, AddValuation.map_zero, gaussFun_zero]
  obtain ⟨m, hm, hmin⟩ := exists_coeff_eq_gaussFun (v := HahnSeries.addVal ℤ k) hp
  let a := (p.coeff m).order
  have hm' : p.coeff m ≠ 0 := mem_support_iff.mp hm
  have ha : (a : WithTop ℤ) = gaussFun (HahnSeries.addVal ℤ k) p := by
    rwa [HahnSeries.addVal_apply_of_ne hm'] at hmin
  have hcoeff : (genericGaussEval p).coeff a ≠ 0 := by
    rw [coeff_genericGaussEval]
    intro hz
    have hL : gaussLayer p a = 0 := IsFractionRing.injective _ B (hz.trans (map_zero emb).symm)
    have he := congrArg (fun q : MvPolynomial σ k => q.coeff m) hL
    rw [coeff_gaussLayer, AddMonoidAlgebra.coeff_zero] at he
    exact hm' (HahnSeries.coeff_order_eq_zero.mp he)
  rw [addVal_apply, ← ha]
  refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff) ?_
  refine HahnSeries.le_orderTop_iff_forall.mpr fun j hj => ?_
  rw [coeff_genericGaussEval]
  suffices hZ : gaussLayer p j = 0 by rw [hZ, map_zero]
  apply MvPolynomial.ext
  intro d
  rw [coeff_gaussLayer, AddMonoidAlgebra.coeff_zero]
  have hLower := gaussFun_le_coeff (v := HahnSeries.addVal ℤ k) p d
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (ha.trans_le hLower))

/-- The ordinary determinant after evaluation at independent constant variables has
its Gauss order. -/
theorem addVal_genericGaussEval_det {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m (MvPolynomial σ (LaurentSeries k))) :
    HahnSeries.addVal ℤ B ((genericGaussEval.mapMatrix A).det) =
      gaussFun (HahnSeries.addVal ℤ k) A.det := by
  rw [← RingHom.map_det, addVal_genericGaussEval]

end Counting.FixedJoin
