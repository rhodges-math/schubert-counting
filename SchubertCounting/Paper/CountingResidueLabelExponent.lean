module

public import SchubertCounting.Paper.CountingResidueLabelSystem
public import SchubertCounting.Paper.CountingValueLatticeField
public import SchubertCounting.Paper.CountingValueLatticeLabel
public import SchubertCounting.Paper.CountingResidueLaurent

/-! # The exponent matrix and valuation tests of the normalized label system -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

variable {Γ k K τ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [Field k] [Field K] [Algebra k K]

omit [Module ℚ Γ] in
/-- The value of a quotient of nonzero elements is the difference of their finite values. -/
theorem val0_div_eq (ν : AddValuation K (WithTop Γ)) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    val0 ν (a / b) = val0 ν a - val0 ν b := by
  rw [div_eq_mul_inv, val0_mul ν ha (inv_ne_zero hb), val0_inv ν hb, sub_eq_add_neg]

variable [Fintype τ]

/-- A family with independent finite values is algebraically independent over the
trivially valued coefficient field. -/
theorem algebraicIndependent_of_indep_values
    (ν : AddValuation K (WithTop Γ)) (r : τ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i))) : AlgebraicIndependent k r := by
  apply algebraicIndependent_iff.mpr
  intro P hP
  by_contra hn
  exact (monomial_reduction_independent ν r P hn hr hConst hW).choose_spec.2.2.1 hP

/-- The valuation of a polynomial at independent values depends only on the vector
of values and the coefficient support. -/
theorem aeval_values_eq_of_generator_values_eq
    (ν : AddValuation K (WithTop Γ)) (r s : τ → K) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i))) (hValues : ∀ i, val0 ν (s i) = val0 ν (r i))
    (P : MvPolynomial τ k) : ν (aeval r P) = ν (aeval s P) := by
  by_cases hp : P = 0
  · simp [hp]
  have hW' : LinearIndependent ℚ (fun i => val0 ν (s i)) := (funext hValues).symm ▸ hW
  obtain ⟨m, hm, hrP, hvr, hmr⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ)
    hConst hr hW hp
  obtain ⟨m', hm', hsP, hvs, hms⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ)
    hConst hs hW' hp
  have he : m = m' := by
    by_contra hn
    have hl := hmr m' hm' (Ne.symm hn)
    have hg := hms m hm hn
    simp only [hValues] at hg
    exact lt_asymm hl hg
  rw [← coe_val0 ν hrP, ← coe_val0 ν hsP, hvr, hvs, he]
  simp only [hValues]

/-- An explicitly least supported monomial computes the finite valuation of the
evaluated polynomial. -/
theorem val0_aeval_of_least_monomial
    (ν : AddValuation K (WithTop Γ)) (r : τ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i))) (P : MvPolynomial τ k)
    (m : τ →₀ ℕ) (hm : m ∈ P.support)
    (hMin : ∀ j ∈ P.support, j ≠ m → ν (residueScaledCoeff r P m) < ν (residueScaledCoeff r P j)) :
    aeval r P ≠ 0 ∧ val0 ν (aeval r P) = ∑ j, m j • val0 ν (r j) := by
  classical
  have hCoeff (a : τ →₀ ℕ) (ha : a ∈ P.support) : ν (residueScaledCoeff r P a) =
      (↑(∑ j, a j • val0 ν (r j)) : WithTop Γ) := by
    have hn := mem_support_iff.mp ha
    obtain ⟨b, hb, hNz, hVal, -⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ)
      hConst hr hW (monomial_eq_zero.not.mpr hn)
    have hba : b = a := Finset.mem_singleton.mp (support_monomial_subset hb)
    change ν (aeval r (monomial a (P.coeff a))) = _
    rw [← coe_val0 ν hNz, hVal, hba]
  obtain ⟨a, ha, hNz, hVal, hOrd⟩ := exists_aeval_monomial_value ν (AddMonoidHom.id Γ)
    hConst hr hW (support_nonempty.mp ⟨m, hm⟩)
  have ha' : a = m := by
    by_contra hn
    have h := hMin a ha hn
    rw [hCoeff m hm, hCoeff a ha, WithTop.coe_lt_coe] at h
    exact lt_asymm h (hOrd m hm (Ne.symm hn))
  exact ⟨hNz, ha' ▸ hVal⟩

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
local notation "σ" => Fin (numParams a a' z)

/-- The difference of the two lowest exponents at a tight nonanchor row is the
specified row of the label. -/
theorem normalized_label_exponents
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (hCarry : ∀ e : LowerPos n, val0 ν (T e.row e.col) -
      val0 ν (T (L.anchor e).row (L.anchor e).col) = ∑ j, L.row e j • val0 ν (r j))
    (d m : σ → σ →₀ ℕ)
    (hUnit : ∀ i : σ, let p := L.nonAnchorAt hL.card_nonAnchor i
      ν (labelCramerRatio k L T r p (labelCol hL p)) = 0)
    (hMin : ∀ i : σ, let p := L.nonAnchorAt hL.card_nonAnchor i
      let D := anchorDetOver a a' z k L
      let N := cramerNumOver a a' z k L p (labelCol hL p)
      d i ∈ D.support ∧ m i ∈ N.support ∧
        (∀ j ∈ D.support, j ≠ d i →
          ν (residueScaledCoeff r D (d i)) < ν (residueScaledCoeff r D j)) ∧
        (∀ j ∈ N.support, j ≠ m i →
          ν (residueScaledCoeff r N (m i)) < ν (residueScaledCoeff r N j))) :
    ∀ i, ordinaryLaurentExponent (m i) = ordinaryLaurentExponent (d i) + L.exponentMatrix i := by
  intro i
  let p := L.nonAnchorAt hL.card_nonAnchor i
  let t := L.anchor p
  let D := anchorDetOver a a' z k L
  let N := cramerNumOver a a' z k L p (labelCol hL p)
  obtain ⟨hd, hm, hdMin, hmMin⟩ := hMin i
  obtain ⟨hDz, hD⟩ := val0_aeval_of_least_monomial ν r hr hConst hW D (d i) hd hdMin
  obtain ⟨hNz, hN⟩ := val0_aeval_of_least_monomial ν r hr hConst hW N (m i) hm hmMin
  have hU : val0 ν (labelCramerRatio k L T r p (labelCol hL p)) = 0 := by
    rw [val0, hUnit i]
    rfl
  have hVal : val0 ν (aeval r N) - val0 ν (aeval r D) =
      val0 ν (T p.row p.col) - val0 ν (T t.row t.col) := by
    change val0 ν ((T (anchorRows z L (labelCol hL p)).row (anchorRows z L (labelCol hL p)).col /
      T p.row p.col) * (aeval r N / aeval r D)) = 0 at hU
    rw [anchorRows_labelCol, val0_mul ν (div_ne_zero (hTn t) (hTn p)) (div_ne_zero hNz hDz),
      val0_div_eq ν (hTn t) (hTn p), val0_div_eq ν hNz hDz] at hU
    exact (eq_neg_of_add_eq_zero_right hU).trans (neg_sub _ _)
  rw [hD, hN, hCarry p] at hVal
  let W (j : σ) := val0 ν (r j)
  have hInd : LinearIndependent ℤ W := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hW
  have hSum : ∑ j, ((m i j : ℤ) - (d i j : ℤ) - L.row p j) • W j = 0 := by
    simp only [sub_smul, natCast_zsmul, Finset.sum_sub_distrib, W]
    exact sub_eq_zero.mpr hVal
  have hc := Fintype.linearIndependent_iff.mp hInd _ hSum
  ext j
  change (m i j : ℤ) = (d i j : ℤ) + L.exponentMatrix i j
  rw [Label.exponentMatrix_apply hL]
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp (hc j))).trans (add_comm _ _)

end Counting
