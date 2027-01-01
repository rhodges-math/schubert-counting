module

public import SchubertCounting.Paper.CountingResidueLabelCount
public import SchubertCounting.Paper.CountingResidueRecoverUnique

/-! # The residue coordinates of a normalized label -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA IsLocalRing MvPolynomial TorusEquations

variable {Γ : Type*} {k K : Type} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

variable (ν : AddValuation K (WithTop Γ))
local notation "O" => ν.toValuation.valuationSubring
local notation "κ" => ResidueField O

omit [Module ℚ Γ] in
/-- Reduction of a value-zero element is a unit of the residue field. -/
noncomputable def valueZeroResidueUnit (a : K) (ha : ν a = 0) : κˣ :=
  Units.mk0 (residue O ⟨a, ha.ge⟩) (by
    rw [ne_eq, residue_eq_zero_iff, ν.toValuation.mem_maximalIdeal_iff]
    change ¬ 0 < ν a
    rw [ha]
    exact lt_irrefl _)

omit [Module ℚ Γ] in
private theorem normalized_residue_coefficient {ι J : Type*} [Fintype J]
    (r : J → K) (j : J) (hj : ν (r j) = 0) (hOther : ∀ l, l ≠ j → 0 < ν (r l))
    (E : MvPolynomial ι O) (lo hi : ι →₀ ℕ) (u : κˣ)
    (hTerms : E.map (residue O) = monomial lo 1 - monomial hi (u : κ))
    (hEval : aeval (fun _ => (1 : K)) E = 1 - ∑ l, r l) :
    u = valueZeroResidueUnit ν (r j) hj := by
  classical
  let R (l : J) : O := ⟨r l, by
    change 0 ≤ ν (r l)
    by_cases e : l = j
    · rw [e, hj]
    · exact (hOther l e).le⟩
  have hMap : (algebraMap O K) (eval (fun _ => (1 : O)) E) = aeval (fun _ => (1 : K)) E :=
    MvPolynomial.eval₂_comp _ _ _
  have hO : eval (fun _ => (1 : O)) E = 1 - ∑ l, R l := by
    apply Subtype.ext
    change (algebraMap O K) (eval (fun _ => (1 : O)) E) = (algebraMap O K) (1 - ∑ l, R l)
    rw [hMap, hEval, map_sub, map_one, map_sum]
    rfl
  have h := congrArg (residue O) hO
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, hTerms] at h
  simp only [Function.comp_apply, map_sub, map_one, map_sum, eval_monomial, Finsupp.prod,
    one_pow, Finset.prod_const_one, mul_one] at h
  rw [Finset.sum_eq_single j] at h
  · exact Units.ext (sub_right_inj.mp h)
  · intro l _ hl
    rw [residue_eq_zero_iff, ν.toValuation.mem_maximalIdeal_iff]
    exact hOther l hl
  · simp

private theorem residue_monomial_point {F : Type*} [Field F] {d : ℕ}
    (t : Fin d → Fˣ) (lo hi : Fin d →₀ ℕ) (m : Fin d → ℤ) (b : Fˣ)
    (hExp : ordinaryLaurentExponent hi = ordinaryLaurentExponent lo + m)
    (hZero : eval (fun j => (t j : F)) (monomial lo 1 - monomial hi (b : F)) = 0) :
    (∏ j, t j ^ m j) = b⁻¹ := by
  let f := torusExponentChar t
  have hEval (a : Fin d →₀ ℕ) (c : F) :
      eval (fun j => (t j : F)) (monomial a c) =
        c * (f (Multiplicative.ofAdd (ordinaryLaurentExponent a)) : Fˣ) := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    change c * (∏ j, (t j : F) ^ a j) = c * ↑(∏ j, t j ^ (a j : ℤ))
    simp only [zpow_natCast, Units.coe_prod, Units.val_pow_eq_pow_val]
  have hShift : Multiplicative.ofAdd (ordinaryLaurentExponent hi) =
      Multiplicative.ofAdd (ordinaryLaurentExponent lo) * Multiplicative.ofAdd m := by
    rw [hExp]
    rfl
  rw [map_sub, sub_eq_zero, hEval, hEval, one_mul, hShift, map_mul, Units.val_mul,
    ← mul_left_comm (f (Multiplicative.ofAdd (ordinaryLaurentExponent lo)) : F)] at hZero
  have hUnit : b * f (Multiplicative.ofAdd m) = 1 := by
    apply Units.ext
    exact mul_left_cancel₀ (f (Multiplicative.ofAdd (ordinaryLaurentExponent lo))).ne_zero
      (hZero.symm.trans (mul_one _).symm)
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hUnit)

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
local notation "σ" => Fin (numParams a a' z)

/-- A solution in the prescribed fiber reduces to the binomial system with exponent
matrix of the label. Each right-hand side is the inverse residue of the corresponding
value-zero Cramer ratio at the chosen scaling tuple. -/
theorem label_residue_binomial
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : LabelCarriesValues L (fun e => val0 ν (T e.row e.col)) (fun i => val0 ν (r i)))
    (hC : LabelConsistentAt (k := k) ν L hL T r) (x : σ → Oˣ)
    (hQ : ChartSolution a a' z T (fun i => r i * (↑(x i) : O))) :
    let t (j : σ) : κˣ := Units.map (residue O).toMonoidHom (x j)
    ∀ i : σ, let p := L.nonAnchorAt hL.card_nonAnchor i
      monomialMap L.exponentMatrix t i =
        (valueZeroResidueUnit ν (labelCramerRatio k L T r p (labelCol hL p))
          (hC.ratio_anchor i))⁻¹ := by
  intro t i
  let D := anchorDetOver a a' z k L
  let p := L.nonAnchorAt hL.card_nonAnchor
  let N (i : σ) := cramerNumOver a a' z k L (p i)
  have hInd := Label.anchorParamValues_independent hL _ _ hω hCarry
  have hW : LinearIndependent ℚ (fun i => val0 ν (r i)) := hInd.comp Sum.inr Sum.inr_injective
  have hN (i : σ) : N i (labelCol hL (p i)) ≠ 0 := by
    intro he
    have hu : ν (labelCramerRatio k L T r (p i) (labelCol hL (p i))) = 0 := hC.ratio_anchor i
    rw [labelCramerRatio, show cramerNumOver a a' z k L (p i) (labelCol hL (p i)) = 0 from he,
      map_zero, zero_div, mul_zero, ν.map_zero] at hu
    exact WithTop.top_ne_zero hu
  obtain ⟨E, lo, hi, u, hTerms, hMin, hEval, hChart⟩ :=
    exists_normalized_label_system ν L hL hz hz' T hT hTn r hr hConst hW
      hC.anchorDet_ne hN hC.ratio_anchor hC.ratio_other
  obtain ⟨_, -, -, hΔ, -⟩ := monomial_reduction_independent ν r D hC.anchorDet_ne hr hConst hW
  have hExp :=
    normalized_label_exponents ν L hL T hTn r hr hConst hW hCarry lo hi hC.ratio_anchor hMin
  have hEOne : aeval (fun _ => (1 : K)) (E i) =
      1 - ∑ j, labelCramerRatio k L T r (p i) j := by
    have he := hEval i (fun _ => (1 : K))
    change aeval (fun _ => (1 : K)) (E i) =
      (aeval (fun j => r j * 1) D - ∑ j : AllowedPos z,
        (T (anchorRows z L j).row (anchorRows z L j).col / T (p i).row (p i).col) *
          aeval (fun j => r j * 1) (N i j)) / aeval r D at he
    have hrOne : (fun j => r j * 1) = r := funext fun j => mul_one (r j)
    rw [hrOne, sub_div, div_self hΔ, Finset.sum_div] at he
    simpa only [labelCramerRatio, ← mul_div_assoc, N, D] using he
  have hU := normalized_residue_coefficient ν (fun j => labelCramerRatio k L T r (p i) j)
    (labelCol hL (p i)) (hC.ratio_anchor i) (hC.ratio_other i) (E i) (lo i) (hi i) (u i)
    (hTerms i) hEOne
  have hZero : eval (fun j => (t j : κ)) ((E i).map (residue O)) = 0 := by
    have h := congrArg (residue O) (((hChart x).2.mp hQ) i)
    rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, map_zero] at h
    exact h
  rw [hTerms] at hZero
  exact (residue_monomial_point t (lo i) (hi i) (L.exponentMatrix i) (u i) (hExp i) hZero).trans
    (congrArg Inv.inv hU)

end Counting
