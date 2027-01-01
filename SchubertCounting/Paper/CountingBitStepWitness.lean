module

public import SchubertCounting.Paper.CountingBitStepTable
public import SchubertCounting.Paper.CountingBitStepRows
public import SchubertCounting.Paper.CountingDigitsBounded

/-! # Integral witnesses for the bit update (Lemma 8.21, (8.22))

For `S ∈ 𝒯` of size `p` and `b ≥ a` there are integral `x`, `y` with
`π^b A'(S)⁻¹ (Id ⊗ η_c) = (Id ⊗ R) x` and `π^b (Id ⊗ η_r) A'(S)⁻¹ = y (Id ⊗ C)`. Each block is
given by Lemma 8.19: the order test (8.20) for a row `θ` compares row `e` of the output at `T`
for `θ, η_c` (whose least order is the generic minimum, by Proposition 7.48) with an entry of the
output of `A'` at `S`, whose order is at least the new generic minimum (Proposition 7.48), which
is at most `a` smaller (Lemma 8.3).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m a n H : ℕ}

section Orders

variable {S : Type*} [DivisionRing S] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The minimum entry order is `⊤` exactly for the zero matrix. -/
theorem minOrd_eq_top {M : Matrix ι κ (Laur S)} : minOrd M = ⊤ ↔ M = 0 := by
  unfold minOrd
  rw [Finset.inf_eq_top_iff]
  constructor
  · intro h
    exact Matrix.ext fun i j => (ordL_eq_top).mp (h (i, j) (Finset.mem_univ _))
  · intro h x _
    rw [h]
    exact (ordL_eq_top).mpr rfl

/-- Every entry has order at least the minimum entry order. -/
theorem minOrd_le_ordL (M : Matrix ι κ (Laur S)) (i : ι) (j : κ) : minOrd M ≤ ordL (M i j) :=
  Finset.inf_le (f := fun x : ι × κ => ordL (M x.1 x.2)) (Finset.mem_univ (i, j))

private theorem ordL_le_of_coeff {x : Laur S} {d : ℤ} (h : coeffL x d ≠ 0) :
    ordL x ≤ (d : WithTop ℤ) := by
  have hx : x ≠ 0 := fun hx => h (by rw [hx]; rfl)
  rw [ordL_of_ne hx, WithTop.coe_le_coe]
  exact ordZ_le h

private theorem minOrd_coe {M : Matrix ι κ (Laur S)} (hM : M ≠ 0) :
    ∃ d : ℤ, minOrd M = d ∧ initMat M = laurCoeffMat M d := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (mt (minOrd_eq_top).mp hM)
  refine ⟨d, hd.symm, ?_⟩
  rw [initMat, ← hd]
  rfl

variable [DecidableEq ι]

/-- An invertible initial matrix gives every row an entry of minimum order. -/
theorem row_inf_le_minOrd {M : Matrix ι ι (Laur S)} (hM : M ≠ 0) (hI : IsUnit (initMat M))
    (e : ι) : Finset.univ.inf (fun j => ordL (M e j)) ≤ minOrd M := by
  obtain ⟨d, hd, hin⟩ := minOrd_coe hM
  rw [hin] at hI
  obtain ⟨u, hu⟩ := hI
  have hrow : ∃ j, coeffL (M e j) d ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun u.mul_inv e) e
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun j _ => ?_))
    rw [hu]
    change coeffL (M e j) d * _ = 0
    rw [h j, zero_mul]
  obtain ⟨j, hj⟩ := hrow
  rw [hd]
  exact (Finset.inf_le (Finset.mem_univ j)).trans (ordL_le_of_coeff hj)

/-- An invertible initial matrix gives every column an entry of minimum order. -/
theorem col_inf_le_minOrd {M : Matrix ι ι (Laur S)} (hM : M ≠ 0) (hI : IsUnit (initMat M))
    (e : ι) : Finset.univ.inf (fun i => ordL (M i e)) ≤ minOrd M := by
  obtain ⟨d, hd, hin⟩ := minOrd_coe hM
  rw [hin] at hI
  obtain ⟨u, hu⟩ := hI
  have hcol : ∃ i, coeffL (M i e) d ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun u.inv_mul e) e
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [hu]
    change _ * coeffL (M i e) d = 0
    rw [h i, mul_zero]
  obtain ⟨i, hi⟩ := hcol
  rw [hd]
  exact (Finset.inf_le (Finset.mem_univ i)).trans (ordL_le_of_coeff hi)

end Orders

/-- Multiplication by `π^b` adds `b` to the order. -/
theorem le_ordL_piPow_mul {y : Laur D} {d d' : ℤ} {a b : ℕ} (hb : a ≤ b) (hdd : |d' - d| ≤ a)
    (hy : (d' : WithTop ℤ) ≤ ordL y) : (d : WithTop ℤ) ≤ ordL (piPow (b : ℤ) * y) := by
  by_cases h0 : y = 0
  · rw [h0, mul_zero, (ordL_eq_top).mpr rfl]
    exact le_top
  · have hne : piPow (b : ℤ) * y ≠ 0 := mul_ne_zero (piPow_ne_zero' _) h0
    rw [ordL_of_ne h0, WithTop.coe_le_coe] at hy
    rw [ordL_of_ne hne, WithTop.coe_le_coe, (ordZ_mul (piPow_ne_zero' _) h0).1, ordZ_piPow]
    rw [abs_le] at hdd
    omega

/-- The output orders at a table point (Proposition 7.48). -/
theorem tablePoint_orders {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
    (hO : OutputOrders D T H a) {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)}
    (hA : IsUnit (genEval A H)) {p : ℕ} {S : Fin m → Matrix (Fin p) (Fin p) K}
    (hS : TablePoint T e S) (ηr ηc : Fin a → Laur D) :
    IsUnit (tensMat A (optLetter S)) ∧
      minOrd (genOut A H ηr ηc) = minOrd (tupOut A S ηr ηc) ∧
      (genOut A H ηr ηc ≠ 0 → IsUnit (initMat (tupOut A S ηr ηc))) := by
  obtain ⟨hT, h⟩ := hO A hA
  cases hS with
  | base => exact ⟨hT, (h ηr ηc 0).1, fun hne => ((h ηr ηc 0).2.2 hne).2.1⟩
  | indiv i => exact ⟨join_isUnit hT _, (h ηr ηc _).2.1, fun hne => ((h ηr ηc _).2.2 hne).2.2⟩
  | simul => exact ⟨join_isUnit hT _, (h ηr ηc _).2.1, fun hne => ((h ηr ηc _).2.2 hne).2.2⟩

/-- The order test of Lemma 8.19 for one block: the generic minimum read at `T` is at most the
order of `π^b` times an entry of the new output at `S`. -/
theorem block_order_test {T : Fin m → Matrix (Fin n) (Fin n) K} {e : Fin n}
    (hO : OutputOrders D T H a) (hBit : BitBound D m H a)
    {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hA : IsUnit (genEval A H))
    (ε : Option (Fin m) → Bool) {p : ℕ} {S : Fin m → Matrix (Fin p) (Fin p) K}
    (hS : TablePoint T e S) {b : ℕ} (hb : a ≤ b) (ηr ηc : Fin a → Laur D) (c j : Fin p)
    (L : WithTop ℤ) (hL : genOut A H ηr ηc ≠ 0 → L ≤ minOrd (tupOut A T ηr ηc)) :
    L ≤ ordL (piPow (b : ℤ) * tupOut (bitPencil ε A) S ηr ηc c j) := by
  obtain ⟨hA', hbit⟩ := hBit A ε hA
  obtain ⟨hzero, hord⟩ := hbit ηr ηc
  have hS' := tablePoint_orders hO hA' hS ηr ηc
  by_cases hg : genOut A H ηr ηc = 0
  · have hg' : minOrd (tupOut (bitPencil ε A) S ηr ηc) = ⊤ := by
      rw [← hS'.2.1, minOrd_eq_top]
      exact hzero.mpr hg
    rw [minOrd_eq_top.mp hg', Matrix.zero_apply, mul_zero, (ordL_eq_top).mpr rfl]
    exact le_top
  · obtain ⟨d, d', hd, hd', hdd⟩ := hord hg
    have hT := tablePoint_orders hO hA (TablePoint.base (e := e)) ηr ηc
    have hLd : L ≤ d := by
      rw [← hd, hT.2.1]
      exact hL hg
    refine hLd.trans (le_ordL_piPow_mul hb hdd ?_)
    rw [← hd', hS'.2.1]
    exact minOrd_le_ordL _ c j

end

end Counting.BitStep
