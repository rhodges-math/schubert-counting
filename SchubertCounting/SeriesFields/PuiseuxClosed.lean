module

public import SchubertCounting.SeriesFields.RamifiedPowerSeries
public import SchubertCounting.SeriesFields.FactorLift
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Batteries.Data.List.Count
public import Init.Data.Repr
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The Puiseux field over an algebraically closed field is algebraically closed

This is the Newton–Puiseux argument. For a monic polynomial of degree `l ≥ 2`,
translate to remove the coefficient of degree `l - 1` (characteristic zero). Let `λ` be the least
slope `ν(aⱼ) / (l - j)` over the nonzero lower coefficients, substitute `t^λ X` and divide by
`t^{lλ}`. The result has coefficients without negative exponents, so it comes from a monic
polynomial over a power series ring `k⟦t^{1/a}⟧`. Its reduction is monic, has zero coefficient of
degree `l - 1` and a nonzero lower coefficient, so it is not a power of a linear polynomial. It
splits into two coprime monic factors of positive degree, the factorization lifts, and induction on
the degree gives a root.
-/

@[expose] public section

namespace SeriesFields

open Polynomial HahnSeries

/-- Translation removes the coefficient of degree `l - 1` of a monic polynomial of degree `l`. -/
theorem exists_taylor_coeff_eq_zero {F : Type*} [Field F] [CharZero F] (P : F[X])
    (hP : P.Monic) {l : ℕ} (hl : P.natDegree = l) (hl0 : 0 < l) :
    ∃ r, (taylor r P).coeff (l - 1) = 0 := by
  refine ⟨-P.coeff (l - 1) / l, ?_⟩
  have hdeg : (hasseDeriv (l - 1) P).natDegree < 2 :=
    (natDegree_hasseDeriv_le P _).trans_lt (by omega)
  rw [taylor_coeff, eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, hasseDeriv_coeff, hasseDeriv_coeff, Nat.zero_add (l - 1),
    show 1 + (l - 1) = l by omega, Nat.choose_self]
  rw [Nat.choose_symm (by omega : 1 ≤ l), Nat.choose_one_right]
  have h1 : P.coeff l = 1 := hl ▸ hP.coeff_natDegree
  rw [h1]
  have : (l : F) ≠ 0 := by exact_mod_cast hl0.ne'
  field_simp
  ring

variable (k : Type*) [Field k]

/-- The monomial `t^q` of the Puiseux field. -/
noncomputable def puiseuxMonomial (q : ℚ) : puiseux k :=
  ⟨single q 1, single_mem_puiseux k q 1⟩

/-- The Puiseux monomial `t^q` as a Hahn series. -/
theorem coe_puiseuxMonomial (q : ℚ) :
    ((puiseuxMonomial k q : puiseux k) : HahnSeries ℚ k) = single q 1 := rfl

/-- The Puiseux monomial `t^q` is nonzero. -/
theorem puiseuxMonomial_ne_zero (q : ℚ) : puiseuxMonomial k q ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [coe_puiseuxMonomial] at this

/-- The reduction of a ramified polynomial reads the coefficients at exponent `0`. -/
theorem coeff_map_constantCoeff (a : ℕ+) (Q' : (PowerSeries k)[X]) (j : ℕ) :
    (Q'.map PowerSeries.constantCoeff).coeff j =
      (((Q'.map (ramPuiseux k a)).coeff j : puiseux k) : HahnSeries ℚ k).coeff 0 := by
  rw [coeff_map, coeff_map, coe_ramPuiseux, coeff_ramPS_zero]

/-- Puiseux series over a field of characteristic zero have characteristic zero. -/
instance [CharZero k] : CharZero (puiseux k) :=
  charZero_of_injective_algebraMap (algebraMap k (puiseux k)).injective

variable {k}

private theorem order_mul_single {x : HahnSeries ℚ k} (hx : x ≠ 0) (g : ℚ) :
    (x * single g 1).order = x.order + g := by
  rw [order_mul hx (by simp), order_single one_ne_zero]

/-- The reduction of the rescaled polynomial is not a power of a linear polynomial: it has zero
coefficient of degree `l - 1` and a nonzero coefficient below. Hence it splits into coprime monic
factors, the first of degree `m` with `0 < m < l`. -/
private theorem exists_coprime_split [IsAlgClosed k] [CharZero k] (R : k[X]) (hR : R.Monic)
    {l : ℕ} (hl : R.natDegree = l) (hl0 : 0 < l) (h1 : R.coeff (l - 1) = 0) {j₀ : ℕ}
    (hj₀ : j₀ < l) (hR0 : R.coeff j₀ ≠ 0) :
    ∃ (f₀ g₀ : k[X]), f₀.Monic ∧ g₀.Monic ∧ IsCoprime f₀ g₀ ∧ R = f₀ * g₀ ∧
      0 < f₀.natDegree ∧ f₀.natDegree < l := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root R
    (by rw [degree_eq_natDegree hR.ne_zero, hl]; simp; omega)
  obtain ⟨g₀, hfac, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR.ne_zero c
  set m := R.rootMultiplicity c
  have hm0 : 0 < m := (rootMultiplicity_pos hR.ne_zero).2 hc
  have hpow : ((X - Polynomial.C c) ^ m).Monic := (monic_X_sub_C c).pow m
  have hg₀ : g₀.Monic := hpow.of_mul_monic_left (hfac ▸ hR)
  have hdeg : m + g₀.natDegree = l := by
    rw [← hl, hfac, hpow.natDegree_mul hg₀, natDegree_pow, natDegree_X_sub_C, mul_one]
  refine ⟨_, g₀, hpow, hg₀, ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 hndvd).pow_left, hfac,
    by rw [natDegree_pow, natDegree_X_sub_C, mul_one]; exact hm0, ?_⟩
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  by_contra hml
  have hg1 : g₀ = 1 := hg₀.natDegree_eq_zero.1 (by omega)
  have hml' : m = l := by omega
  have hRl : R = (X - Polynomial.C c) ^ l := by rw [hfac, hg1, mul_one, hml']
  have hnext : R.nextCoeff = l • (-c) := by
    rw [hRl, (monic_X_sub_C c).nextCoeff_pow, nextCoeff_X_sub_C]
  rw [nextCoeff_of_natDegree_pos (hl ▸ hl0), hl, h1, nsmul_eq_mul] at hnext
  have hc0 : c = 0 := by
    have : (l : k) ≠ 0 := by exact_mod_cast hl0.ne'
    have := hnext.symm
    rw [mul_neg, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left ‹_›
  rw [hRl, hc0, map_zero, sub_zero, coeff_X_pow, ite_eq_right_iff.2 (by omega)] at hR0
  exact hR0 rfl

/-- **Newton–Puiseux.** Every monic polynomial of positive degree over the Puiseux field of an
algebraically closed field of characteristic zero has a root. -/
theorem puiseux_exists_root [IsAlgClosed k] [CharZero k] (l : ℕ) :
    ∀ P : (puiseux k)[X], P.Monic → P.natDegree = l → 0 < l → ∃ z, P.IsRoot z := by
  classical
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro P hP hl hl0
  by_cases hl1 : l = 1
  · exact exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hP.ne_zero, hl, hl1]; rfl)
  -- translation
  obtain ⟨r, hr⟩ := exists_taylor_coeff_eq_zero P hP hl hl0
  set P₁ := taylor r P
  have hP₁ : P₁.Monic := by
    rw [Monic, leadingCoeff_taylor]; exact hP
  have hP₁l : P₁.natDegree = l := by rw [natDegree_taylor, hl]
  suffices h : ∃ z, P₁.IsRoot z by
    obtain ⟨z, hz⟩ := h
    exact ⟨z + r, by rw [IsRoot, ← taylor_eval]; exact hz⟩
  by_cases h0 : P₁.coeff 0 = 0
  · exact ⟨0, by rw [IsRoot, ← coeff_zero_eq_eval_zero, h0]⟩
  -- the least slope of the Newton polygon
  let a : ℕ → HahnSeries ℚ k := fun j => (P₁.coeff j : HahnSeries ℚ k)
  have ha0 : ∀ j, a j = 0 ↔ P₁.coeff j = 0 := fun j => by
    simp only [a]; exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  let S := (Finset.range l).filter fun j => P₁.coeff j ≠ 0
  have hS : S.Nonempty := ⟨0, by simp [S, hl0, h0]⟩
  let lam : ℚ := S.inf' hS fun j => (a j).order / ((l - j : ℕ) : ℚ)
  have hslope : ∀ j, a j ≠ 0 → ((l - j : ℕ) : ℚ) * lam ≤ (a j).order := by
    intro j hj
    by_cases hjl : j < l
    · have hjS : j ∈ S := by simp [S, hjl, (ha0 j).not.1 hj]
      have hpos : (0 : ℚ) < ((l - j : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < l - j)
      have := S.inf'_le (fun j => (a j).order / ((l - j : ℕ) : ℚ)) hjS
      rw [← le_div_iff₀' hpos]; exact this
    · have hjl' : j = l := by
        by_contra hne
        exact hj ((ha0 j).2 (coeff_eq_zero_of_natDegree_lt (by omega)))
      subst hjl'
      have : a j = 1 := by
        simp only [a]; rw [← hP₁l, hP₁.coeff_natDegree]; rfl
      rw [this, Nat.sub_self, Nat.cast_zero, zero_mul, order_one]
  obtain ⟨j₀, hj₀S, hj₀⟩ := S.exists_mem_eq_inf' hS fun j => (a j).order / ((l - j : ℕ) : ℚ)
  simp only [S, Finset.mem_filter, Finset.mem_range] at hj₀S
  -- rescaling by `t^λ`
  set u := puiseuxMonomial k (-lam)
  set Q := scaleRoots P₁ u
  have hQ : Q.Monic := (monic_scaleRoots_iff u).2 hP₁
  have hQl : Q.natDegree = l := by rw [natDegree_scaleRoots, hP₁l]
  have hQc : ∀ j, (Q.coeff j : HahnSeries ℚ k) = a j * single (-(((l - j : ℕ) : ℚ) * lam)) 1 := by
    intro j
    rw [coeff_scaleRoots, hP₁l, IntermediateField.coe_mul, IntermediateField.coe_pow,
      coe_puiseuxMonomial, single_pow, one_pow, nsmul_eq_mul, mul_neg]
  have hQord : ∀ j, Q.coeff j ≠ 0 → 0 ≤ (Q.coeff j : HahnSeries ℚ k).order := by
    intro j hj
    have hj' : a j ≠ 0 := by
      intro h; apply hj; apply Subtype.ext; rw [hQc, h, zero_mul]; rfl
    rw [hQc, order_mul_single hj']
    linarith [hslope j hj']
  have hneg : ∀ i : Fin (l + 1), ∀ q < 0, (Q.coeff i : HahnSeries ℚ k).coeff q = 0 := by
    intro i q hq
    by_cases hi : Q.coeff i = 0
    · rw [hi]; rfl
    · exact coeff_eq_zero_of_lt_order (hq.trans_le (hQord i hi))
  obtain ⟨b, hb⟩ := exists_forall_mem_range_ramPS k (fun i : Fin (l + 1) =>
    (Q.coeff i : HahnSeries ℚ k)) (fun i => (Q.coeff i).2) hneg
  have hlifts : Q ∈ lifts (ramPuiseux k b) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n < l + 1
    · obtain ⟨y, hy⟩ := hb ⟨n, hn⟩
      exact ⟨y, Subtype.ext hy⟩
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  obtain ⟨Q', hQ'map, hQ'deg, hQ'⟩ := lifts_and_natDegree_eq_and_monic hlifts hQ
  -- the reduction
  set R := Q'.map PowerSeries.constantCoeff
  have hRc : ∀ j, R.coeff j = (Q.coeff j : HahnSeries ℚ k).coeff 0 := fun j => by
    rw [coeff_map_constantCoeff k b, hQ'map]
  have hR : R.Monic := hQ'.map _
  have hRl : R.natDegree = l := by rw [hQ'.natDegree_map, hQ'deg, hQl]
  have hR1 : R.coeff (l - 1) = 0 := by
    rw [hRc, hQc, show a (l - 1) = 0 from (ha0 _).2 hr, zero_mul]; rfl
  have hR0 : R.coeff j₀ ≠ 0 := by
    have hj' : a j₀ ≠ 0 := (ha0 j₀).not.2 hj₀S.2
    have := hj₀S.1
    have hpos : (0 : ℚ) < ((l - j₀ : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < l - j₀)
    have hord : (Q.coeff j₀ : HahnSeries ℚ k).order = 0 := by
      have hlam : lam = (a j₀).order / ((l - j₀ : ℕ) : ℚ) := hj₀
      rw [hQc, order_mul_single hj', hlam, mul_div_cancel₀ _ hpos.ne', add_neg_cancel]
    have hne : (Q.coeff j₀ : HahnSeries ℚ k) ≠ 0 := by
      rw [hQc]; exact mul_ne_zero hj' (by simp)
    rw [hRc, ← hord, ← leadingCoeff_eq]
    exact leadingCoeff_ne_zero.2 hne
  -- split, lift and recurse
  obtain ⟨f₀, g₀, hf₀, hg₀, hcop, hfac, hm0, hml⟩ :=
    exists_coprime_split R hR hRl hl0 hR1 hj₀S.1 hR0
  obtain ⟨f, g, hf, -, hfd, -, hQ'fg⟩ := exists_monic_factors_lift Q' hQ' f₀ g₀ hf₀ hg₀ hcop hfac
  obtain ⟨z, hz⟩ := ih _ hml (f.map (ramPuiseux k b)) (hf.map _)
    (by rw [hf.natDegree_map, hfd]) hm0
  have hQz : Q.IsRoot z := by
    rw [IsRoot, ← hQ'map, hQ'fg, Polynomial.map_mul, eval_mul, hz.eq_zero, zero_mul]
  have hu : u ≠ 0 := puiseuxMonomial_ne_zero k _
  refine ⟨u⁻¹ * z, ?_⟩
  have key := scaleRoots_eval₂_mul (p := P₁) (RingHom.id (puiseux k)) (u⁻¹ * z) u
  rw [RingHom.id_apply, mul_inv_cancel_left₀ hu, eval₂_id, eval₂_id] at key
  have h2 : u ^ P₁.natDegree * P₁.eval (u⁻¹ * z) = 0 := key.symm.trans hQz.eq_zero
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hu)

/-- **The Puiseux field over an algebraically closed field of characteristic zero is
algebraically closed** (the Newton–Puiseux theorem). -/
theorem puiseux_isAlgClosed [IsAlgClosed k] [CharZero k] : IsAlgClosed (puiseux k) :=
  IsAlgClosed.of_exists_root _ fun P hP hirr =>
    puiseux_exists_root P.natDegree P hP rfl
      (natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr))

end SeriesFields
