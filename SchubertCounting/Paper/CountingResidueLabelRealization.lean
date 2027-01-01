module

public import SchubertCounting.Paper.CountingResidueLabelExponent

/-! # Realizing the valuation vector of a label -/

@[expose] public section

namespace Counting

open Matrix Submodule

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ]

omit [Module ℚ Γ] in
private theorem value_pow (ν : AddValuation K (WithTop Γ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    val0 ν (x ^ n) = n • val0 ν x := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 ν (pow_ne_zero _ hx), ν.map_pow, ← coe_val0 ν hx, WithTop.coe_nsmul]

omit [Module ℚ Γ] in
private theorem value_zpow (ν : AddValuation K (WithTop Γ)) {x : K} (hx : x ≠ 0) (n : ℤ) :
    val0 ν (x ^ n) = n • val0 ν x := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, value_pow ν hx, natCast_zsmul]
  | negSucc m =>
    rw [zpow_negSucc, val0_inv ν (pow_ne_zero _ hx), value_pow ν hx, Int.negSucc_eq,
      neg_smul]
    have h : (↑m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by simp
    rw [h, natCast_zsmul]

variable [IsAlgClosed K]

/-- Any rational multiple of a nonzero element's value is itself the value of a
nonzero element. -/
theorem exists_val0_rat_smul (ν : AddValuation K (WithTop Γ)) {x : K} (hx : x ≠ 0) (q : ℚ) :
    ∃ y : K, y ≠ 0 ∧ val0 ν y = q • val0 ν x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ q.num) q.den_pos
  have hyn : y ≠ 0 := by
    intro h
    subst y
    exact zpow_ne_zero _ hx (hy.symm.trans (zero_pow q.den_nz))
  have h := congrArg (val0 ν) hy
  rw [value_pow ν hyn, value_zpow ν hx, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  refine ⟨y, hyn, ?_⟩
  have he : (q.den : ℚ) • val0 ν y = (q.den : ℚ) • (q • val0 ν x) := by
    rwa [smul_smul, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
  have hh := congrArg (fun t : Γ => (q.den : ℚ)⁻¹ • t) he
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hden, one_mul, one_smul] using hh

/-- Every value in the rational span of finitely many given values is realized. -/
theorem exists_val0_of_mem_finite_span {ι : Type*} [Fintype ι]
    (ν : AddValuation K (WithTop Γ)) (g : ι → K) (hg : ∀ i, g i ≠ 0)
    {w : Γ} (hw : w ∈ span ℚ (Set.range fun i => val0 ν (g i))) :
    ∃ y : K, y ≠ 0 ∧ val0 ν y = w := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hw
  choose y hy hval using fun i => exists_val0_rat_smul ν (hg i) (c i)
  have hProd (s : Finset ι) : val0 ν (∏ i ∈ s, y i) = ∑ i ∈ s, val0 ν (y i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        val0_mul ν (hy i) (Finset.prod_ne_zero_iff.mpr fun j _ => hy j), ih]
  exact ⟨∏ i, y i, Finset.prod_ne_zero_iff.mpr fun i _ => hy i,
    (hProd Finset.univ).trans ((Finset.sum_congr rfl fun i _ => hval i).trans hc)⟩

variable {n d : ℕ} {z : Equiv.Perm (Fin n)}

/-- The prescribed valuation fiber of every label is nonempty. Invert the exponent
matrix over the rationals and realize the resulting rational combinations in the
algebraically closed valued field. -/
theorem exists_label_scaling_tuple (ν : AddValuation K (WithTop Γ)) (L : Label n d)
    (hL : L.IsLabel z) (g : LowerPos n → K) (hg : ∀ e, g e ≠ 0) :
    ∃ r : Fin d → K, (∀ j, r j ≠ 0) ∧
      ∀ e, val0 ν (g e) - val0 ν (g (L.anchor e)) = ∑ j, L.row e j • val0 ν (r j) := by
  classical
  let ω (e : LowerPos n) := val0 ν (g e)
  let S := span ℚ (Set.range ω)
  let A := L.exponentMatrix.map (Int.castRingHom ℚ)
  let D (i : Fin d) := ω (L.nonAnchorAt hL.card_nonAnchor i) -
    ω (L.anchor (L.nonAnchorAt hL.card_nonAnchor i))
  let W (i : Fin d) := ∑ j, A⁻¹ i j • D j
  have hA : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    have he : A.det = (L.exponentMatrix.det : ℚ) := (RingHom.map_det _ _).symm
    exact he.trans_ne (Int.cast_ne_zero.mpr hL.det_ne)
  have hW (i : Fin d) : W i ∈ S := S.sum_mem fun j _ =>
    S.smul_mem _
      (S.sub_mem (subset_span (Set.mem_range_self _)) (subset_span (Set.mem_range_self _)))
  choose r hr hvalue using fun i => exists_val0_of_mem_finite_span ν g hg (hW i)
  refine ⟨r, hr, fun e => ?_⟩
  by_cases he : L.anchor e = e
  · simp [he, hL.row_anchor e he]
  obtain ⟨i, rfl⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
  have hEq : ∑ j, A i j • W j = D i := by
    simp only [W, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hA]
    change ∑ j, (1 : Matrix (Fin d) (Fin d) ℚ) i j • D j = D i
    simp [Matrix.one_apply]
  change D i = _
  rw [← hEq]
  apply Finset.sum_congr rfl
  intro j _
  change (↑(L.exponentMatrix i j) : ℚ) • W j = _
  rw [Label.exponentMatrix_apply hL, Int.cast_smul_eq_zsmul, hvalue j]

end Counting
