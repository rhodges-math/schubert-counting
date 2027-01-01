module

public import SchubertCounting.Paper.CountingRankOrdAdd

/-!
# Additivity of `orddet`, continued

* `rightRank_mul_of_ker_le`: if `ker X ⊆ im Y` then `rank XY + m = rank X + rank Y`;
* `ker_truncMat_shifted`: modulo `π^N`, the kernel of an integral `A` of order `a` consists of
  vectors vanishing below level `N - a`;
* `shifted_mem_range`: every vector vanishing below level `b` is in the image modulo `π^N` of
  an integral `B` of order `b`;
* `IsOrdDet.mul`: **`orddet(AB) = orddet A + orddet B`**;
* `HasVol.unique`: the volume exponent of a lattice does not depend on the basis.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D]

section Linear

variable {p : Type*} [Fintype p]

/-- If `ker X ⊆ im Y`, then `rank XY + |p| = rank X + rank Y`. -/
theorem rightRank_mul_of_ker_le (X Y : Matrix p p D)
    (h : rightKer X ≤ LinearMap.range (mulVecRight Y)) :
    rightRank (X * Y) + Fintype.card p = rightRank X + rightRank Y := by
  let W := LinearMap.range (mulVecRight Y)
  let f := (mulVecRight X).domRestrict W
  have hrange : LinearMap.range f = LinearMap.range (mulVecRight (X * Y)) := by
    rw [LinearMap.range_domRestrict]
    have : mulVecRight (X * Y) = (mulVecRight X).comp (mulVecRight Y) :=
      LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, mulVecRight_apply, Matrix.mulVec_mulVec]
    rw [this, LinearMap.range_comp]
  have hker : finrank Dᵐᵒᵖ (LinearMap.ker f) = rightNullity X := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  have h2 := rightRank_add_rightNullity X
  rw [rightRank, rightRank]
  change finrank Dᵐᵒᵖ (LinearMap.range (mulVecRight (X * Y))) + rightNullity X = finrank Dᵐᵒᵖ W
    at hrn
  rw [rightRank] at h2
  change _ + _ = finrank Dᵐᵒᵖ (LinearMap.range (mulVecRight X)) + finrank Dᵐᵒᵖ W
  omega

end Linear

section Shift

variable {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}

/-- A vector modulo `π^N` vanishing at the levels below `t`. -/
def IsShifted (t : ℕ) (z : n × Fin N → D) : Prop := ∀ q : n × Fin N, (q.2 : ℕ) < t → z q = 0

omit [Fintype n] [DecidableEq n] in
/-- Vanishing below a level implies vanishing below any lower level. -/
theorem IsShifted.mono {t t' : ℕ} {z : n × Fin N → D} (h : IsShifted t z) (ht : t' ≤ t) :
    IsShifted t' z := fun q hq => h q (by omega)

omit [DecidableEq n] in
/-- Truncated matrices preserve the vectors vanishing below a level. -/
theorem IsShifted.truncMat {t : ℕ} {z : n × Fin N → D} (h : IsShifted t z)
    (X : Matrix n n (Laur D)) : IsShifted t (truncMat N X *ᵥ z) := fun q hq => by
  simp only [Matrix.mulVec, dotProduct, Counting.truncMat]
  refine Finset.sum_eq_zero fun q' _ => ?_
  split_ifs with h'
  · rw [h q' (by omega), mul_zero]
  · rw [zero_mul]

/-- The truncation of `diag(π^{μ_i})` shifts each coordinate up by `μ_i`. -/
theorem truncMat_diag_mulVec (μ : n → ℕ) (v : n × Fin N → D) (q : n × Fin N) :
    (truncMat N (diagonal fun i => (piPow (μ i) : Laur D)) *ᵥ v) q =
      if h : μ q.1 ≤ q.2 then v (q.1, ⟨q.2 - μ q.1, by omega⟩) else 0 := by
  simp only [Matrix.mulVec, dotProduct, truncMat_diag]
  split_ifs with h
  · rw [Finset.sum_eq_single (q.1, ⟨q.2 - μ q.1, by omega⟩)]
    · rw [ite_eq_left ⟨rfl, by simp only; omega⟩, one_mul]
    · rintro ⟨j, b⟩ _ hne
      rw [ite_eq_right, zero_mul]
      rintro ⟨h1, h2⟩
      simp only at h1 h2
      subst h1
      exact hne (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · simp
  · refine Finset.sum_eq_zero fun ⟨j, b⟩ _ => ?_
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    omega

end Shift

section Additive

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Modulo `π^N`, the kernel of an integral `A` of order `a ≤ N` vanishes below level `N - a`. -/
theorem ker_truncMat_shifted {A : Matrix n n (Laur D)} {a : ℤ} (hA : IsIntMat A)
    (h : IsOrdDet A a) (N : ℕ) (z : n × Fin N → D) (hz : truncMat N A *ᵥ z = 0) :
    IsShifted (N - a.toNat) z := by
  obtain ⟨P, Q, μ, hP, hQ, hAe, hsum⟩ := h.exists_nat hA
  obtain ⟨hQm, Qi, hQi, hQr, hQl⟩ := hQ
  have hle : ∀ i, μ i ≤ a.toNat := fun i => by
    have := Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have ht : truncMat N A = truncMat N P * (truncMat N (diagonal fun i => (piPow (μ i) : Laur D)) *
      truncMat N Q) := by
    rw [hAe, truncMat_mul (isIntMat_mul hP.1 (isIntMat_diag μ)) hQm,
      truncMat_mul hP.1 (isIntMat_diag μ), Matrix.mul_assoc]
  rw [ht, ← Matrix.mulVec_mulVec] at hz
  have hw := ((isUnit_iff_mulVec_eq_zero _).mp (isUnit_truncMat hP)) _ hz
  rw [← Matrix.mulVec_mulVec] at hw
  have hsh : IsShifted (N - a.toNat) (truncMat N Q *ᵥ z) := fun q hq => by
    have hlt : (q.2 : ℕ) + μ q.1 < N := by have := hle q.1; omega
    have := congrFun hw (q.1, ⟨q.2 + μ q.1, hlt⟩)
    rw [truncMat_diag_mulVec] at this
    simpa using this
  have hz' : z = truncMat N Qi *ᵥ (truncMat N Q *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, ← truncMat_mul hQi hQm, hQl, truncMat_one, Matrix.one_mulVec]
  rw [hz']
  exact hsh.truncMat Qi

/-- Every vector vanishing below level `b` is in the image modulo `π^N` of an integral `B` of
order `b`. -/
theorem shifted_mem_range {B : Matrix n n (Laur D)} {b : ℤ} (hB : IsIntMat B)
    (h : IsOrdDet B b) (N : ℕ) (w : n × Fin N → D) (hw : IsShifted b.toNat w) :
    ∃ v, truncMat N B *ᵥ v = w := by
  obtain ⟨P, Q, μ, hP, hQ, hBe, hsum⟩ := h.exists_nat hB
  obtain ⟨hPm, Pi, hPi, hPr, hPl⟩ := hP
  obtain ⟨hQm, Qi, hQi, hQr, hQl⟩ := hQ
  have hle : ∀ i, μ i ≤ b.toNat := fun i => by
    have := Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  let w' := truncMat N Pi *ᵥ w
  have hw' : IsShifted b.toNat w' := hw.truncMat Pi
  let v0 : n × Fin N → D := fun q => if h : (q.2 : ℕ) + μ q.1 < N then w' (q.1, ⟨q.2 + μ q.1, h⟩)
    else 0
  have hv0 : truncMat N (diagonal fun i => (piPow (μ i) : Laur D)) *ᵥ v0 = w' := by
    funext q
    rw [truncMat_diag_mulVec]
    split_ifs with h1
    · simp only [v0]
      rw [dite_eq_left (by omega)]
      congr 2
      exact Fin.ext (Nat.sub_add_cancel h1)
    · exact (hw' q (by have := hle q.1; omega)).symm
  refine ⟨truncMat N Qi *ᵥ v0, ?_⟩
  rw [hBe, truncMat_mul (isIntMat_mul hPm (isIntMat_diag μ)) hQm,
    truncMat_mul hPm (isIntMat_diag μ), Matrix.mulVec_mulVec, Matrix.mul_assoc _ (truncMat N Q),
    ← truncMat_mul hQm hQi, hQr, truncMat_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv0,
    Matrix.mulVec_mulVec, ← truncMat_mul hPm hPi, hPr, truncMat_one, Matrix.one_mulVec]

/-- Additivity for integral squares. -/
theorem isOrdDet_mul_of_int {A B : Matrix n n (Laur D)} {a b : ℤ} (hA : IsIntMat A)
    (hB : IsIntMat B) (ha : IsOrdDet A a) (hb : IsOrdDet B b) : IsOrdDet (A * B) (a + b) := by
  obtain ⟨c, hc⟩ := exists_isOrdDet (ha.isUnit.mul hb.isUnit)
  have hAB := isIntMat_mul hA hB
  have ha0 := ha.nonneg hA
  have hb0 := hb.nonneg hB
  have hc0 := hc.nonneg hAB
  let N : ℕ := (a + b + c).toNat
  have r1 := rank_truncMat_add hA ha N (by omega)
  have r2 := rank_truncMat_add hB hb N (by omega)
  have r3 := rank_truncMat_add hAB hc N (by omega)
  have hker : rightKer (truncMat N A) ≤ LinearMap.range (mulVecRight (truncMat N B)) := by
    intro z hz
    obtain ⟨v, hv⟩ := shifted_mem_range hB hb N z
      ((ker_truncMat_shifted hA ha N z (mem_rightKer.mp hz)).mono (by omega))
    exact ⟨v, hv⟩
  have hprod := rightRank_mul_of_ker_le _ _ hker
  rw [← truncMat_mul hA hB] at hprod
  have hcard : Fintype.card (n × Fin N) = Fintype.card n * N := by
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hprod
  have : c = a + b := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hprod
    push_cast at this
    linarith
  rwa [← this]

/-- **`orddet(AB) = orddet A + orddet B`.** -/
theorem IsOrdDet.mul {A B : Matrix n n (Laur D)} {a b : ℤ} (ha : IsOrdDet A a)
    (hb : IsOrdDet B b) : IsOrdDet (A * B) (a + b) := by
  obtain ⟨j, hj⟩ := ha.exists_int_scale
  obtain ⟨j', hj'⟩ := hb.exists_int_scale
  have h := isOrdDet_mul_of_int hj hj' (ha.scale j) (hb.scale j')
  have e : diagonal (fun _ => piPow j) * A * (diagonal (fun _ => piPow j') * B) =
      diagonal (fun _ => (piPow (j + j') : Laur D)) * (A * B) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ← piPow_scalar_comm j' A, ← diag_piPow_mul]
    simp only [Matrix.mul_assoc]
  rw [e] at h
  convert h.unscale using 1
  ring

/-- Over a division ring, a right inverse of a square matrix is a two-sided inverse. -/
theorem mul_eq_one_comm_of_divisionRing {E : Type*} [DivisionRing E] {X Y : Matrix n n E}
    (h : X * Y = 1) : Y * X = 1 := by
  have hY : IsUnit Y := (isUnit_iff_mulVec_eq_zero Y).mpr fun v hv => by
    have := congrArg (fun w => X *ᵥ w) hv
    simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.mulVec_zero] using this
  obtain ⟨y, rfl⟩ := hY
  have hX : X = ((y⁻¹ : (Matrix n n E)ˣ) : Matrix n n E) := by
    have := congrArg (fun Z => Z * ((y⁻¹ : (Matrix n n E)ˣ) : Matrix n n E)) h
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul] using this
  rw [hX, Units.mul_inv]

/-- Two bases of the same lattice differ by a unit over `𝒪`. -/
theorem exists_intUnit_of_latOf_eq {G G' : Matrix n n (Laur D)} (hG : IsUnit G)
    (h : latOf G = latOf G') : ∃ U, IsIntUnit U ∧ G' = G * U := by
  have hcol : ∀ {X Y : Matrix n n (Laur D)}, latOf X ⊆ latOf Y →
      ∃ U, IsIntMat U ∧ X = Y * U := by
    intro X Y hXY
    have : ∀ j, ∃ u : n → Laur D, (∀ i, IsIntL (u i)) ∧ X *ᵥ Pi.single j 1 = Y *ᵥ u :=
      fun j => hXY ⟨Pi.single j 1, fun i => by
        rw [Pi.single_apply]; split_ifs
        · exact isIntL_one
        · exact isIntL_zero, rfl⟩
    choose u hu hXu using this
    refine ⟨fun i j => u j i, fun i j => hu j i, Matrix.ext fun i j => ?_⟩
    have := congrFun (hXu j) i
    rw [mulVec_single_apply, mul_one] at this
    rw [this]
    rfl
  obtain ⟨U, hU, hGU⟩ := hcol h.symm.le
  obtain ⟨U', hU', hGU'⟩ := hcol h.le
  obtain ⟨g, rfl⟩ := hG
  have h1 : U * U' = 1 := by
    have : (g : Matrix n n (Laur D)) * (U * U') = g * 1 := by
      rw [Matrix.mul_one, ← Matrix.mul_assoc, ← hGU, ← hGU']
    have := congrArg (fun X => ((g⁻¹ : (Matrix n n (Laur D))ˣ) : Matrix n n (Laur D)) * X) this
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using this
  exact ⟨U, ⟨hU, U', hU', h1, mul_eq_one_comm_of_divisionRing h1⟩, hGU⟩

/-- **The volume exponent of a lattice is well defined.** -/
theorem HasVol.unique {V : Set (n → Laur D)} {v v' : ℤ} (h : HasVol V v) (h' : HasVol V v') :
    v = v' := by
  obtain ⟨G, hG, hGV, hGd⟩ := h
  obtain ⟨G', -, hGV', hGd'⟩ := h'
  obtain ⟨U, hU, rfl⟩ := exists_intUnit_of_latOf_eq hG (hGV.trans hGV'.symm)
  have := hGd.mul hU.isOrdDet
  rw [add_zero] at this
  exact isOrdDet_unique this hGd'

end Additive

end Counting
