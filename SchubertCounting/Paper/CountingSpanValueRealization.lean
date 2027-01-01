module

public import SchubertCounting.Paper.CountingSpanGenericValuation
public import Mathlib.Tactic.FieldSimp

/-!
# Realizing rational combinations of the target values

The algebraic generic field contains all the roots needed to divide a
coordinate value by a positive integer. Products of these scaled
coordinates realize every member of the rational value span.
-/

@[expose] public section

namespace Counting

open Finset

variable {K : Type*} [Field K]

private theorem val0_pow_target (ν : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) (m : ℕ) :
    val0 ν (x ^ m) = (m : ℝ) * val0 ν x := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 ν (pow_ne_zero _ hx), ν.map_pow, ← coe_val0 ν hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

private theorem val0_zpow_target (ν : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) (m : ℤ) :
    val0 ν (x ^ m) = (m : ℝ) * val0 ν x := by
  cases m with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, val0_pow_target ν hx, Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc, val0_inv ν (pow_ne_zero _ hx), val0_pow_target ν hx, Int.cast_negSucc]
    push_cast
    ring

private theorem val0_prod_target {ι : Type*} (ν : AddValuation K (WithTop ℝ))
    (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ≠ 0) :
    val0 ν (∏ i ∈ s, f i) = ∑ i ∈ s, val0 ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hn : ∀ j ∈ s, f j ≠ 0 := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi,
      val0_mul ν (h i (mem_insert_self _ _)) (prod_ne_zero_iff.2 hn),
      ih hn]

/-- Over an algebraically closed valued field each rational multiple of a nonzero
element's finite value is realized by another nonzero element. -/
theorem exists_val0_rat_mul [IsAlgClosed K] (ν : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0)
    (q : ℚ) : ∃ z : K, z ≠ 0 ∧ val0 ν z = (q : ℝ) * val0 ν x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ q.num) q.den_pos
  have hxq : x ^ q.num ≠ 0 := zpow_ne_zero _ hx
  have hz₀ : z ≠ 0 := by
    intro h
    subst z
    exact hxq (hz.symm.trans (zero_pow q.den_nz))
  have h := congrArg (val0 ν) hz
  rw [val0_pow_target ν hz₀, val0_zpow_target ν hx] at h
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  refine ⟨z, hz₀, ?_⟩
  have hDiv : val0 ν z = (q.num : ℝ) * val0 ν x / (q.den : ℝ) :=
    (eq_div_iff hden).2 (by simpa only [mul_comm] using h)
  rw [hDiv, Rat.cast_def]
  ring

/-- Every finite rational combination of the target values is realized in the
algebraic closure of the geometric generic field. -/
theorem exists_genericValuation_combination {n : ℕ} (ω : LowerPos n → ℝ)
    (c : LowerPos n → ℚ) :
    ∃ x : GenericTargetClosure n, x ≠ 0 ∧
      val0 (geometricGenericValuation ω) x = ∑ e, (c e : ℝ) * ω e := by
  classical
  let ν := geometricGenericValuation ω
  have h (e : LowerPos n) : ∃ x : GenericTargetClosure n, x ≠ 0 ∧
      val0 ν x = (c e : ℝ) * ω e := by
    have he := exists_val0_rat_mul ν (geometricGenericTarget_ne_zero e.property) (c e)
    have ht : val0 ν (geometricGenericTarget n e.row e.col) = ω e :=
      congrFun (geometricGenericValuation_target_val0 ω) e
    obtain ⟨y, hy, hval⟩ := he
    exact ⟨y, hy, hval.trans (congrArg ((c e : ℝ) * ·) ht)⟩
  choose f hn hf using h
  refine ⟨∏ i, f i, prod_ne_zero_iff.2 (fun i _ => hn i), ?_⟩
  change val0 ν (∏ i, f i) = _
  rw [val0_prod_target ν _ _ (fun i _ => hn i)]
  exact sum_congr rfl fun i _ => hf i

/-- Every value in the rational span of the target values occurs at a nonzero
element of the geometric generic field. -/
theorem exists_genericValuation_of_mem_span {n : ℕ} (ω : LowerPos n → ℝ)
    {t : ℝ} (ht : t ∈ Submodule.span ℚ (Set.range ω)) :
    ∃ x : GenericTargetClosure n, x ≠ 0 ∧ val0 (geometricGenericValuation ω) x = t := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp ht
  obtain ⟨x, hx, hv⟩ := exists_genericValuation_combination ω c
  exact ⟨x, hx, hv.trans (by simpa only [Rat.smul_def] using hc)⟩

end Counting
