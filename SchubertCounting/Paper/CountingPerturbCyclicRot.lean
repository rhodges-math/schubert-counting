module

public import SchubertCounting.Paper.CountingPerturbCyclicValue
public import SchubertCounting.Paper.CountingPerturbRotationCost
public import SchubertCounting.Paper.CountingPerturbCyclic
public import SchubertCounting.Paper.CountingPerturbCenter
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The rotated target has independent strictly Monge values

Suppose the lower entries of `g` have independent strictly Monge values. The same holds for
`R(g)`. Comparing the costs of the two minors gives the rotation values `ρ_{rs}`. The diagonal
values are recovered from `ρ_ss`. Differencing `ρ_rs − ρ_ss` in `s` then recovers every vertical
difference in the lower triangle, so this linear transformation is invertible over the integers.
Summing over an adjacent subdivision gives (2.46) on every available rectangle.

Over `𝔽`, for a valued target `g` (`IsValuedTarget ω g`) with independent strictly Monge `ω`:
* `natVal ω i j`: the values on natural indices; `rotPosVal ω e`: the rotation value at the
  position `e` of `R(g)` (zero-based: `ρ` at `(n-1-e.row, n-1-e.col)`);
* `isMongeTarget_of_valued`: `g` is a strictly Monge target for `val b`;
* `sum_succAbove_sub`: the cancellation of the two increasing matchings;
* **`rotTarget_valued`**: `R(g) = P_{w₀} U⁻¹ P_{w₀} D_g` is a valued target with values
  `rotPosVal ω` (for `W = U⁻¹` upper unitriangular killing the corners of `g`);
* **`rotPosVal_strictMonge`**: these values are strictly Monge (2.46);
* **`rotPosVal_linearIndependent`**: they are linearly independent over `ℚ`.
-/

@[expose] public section

namespace Counting

open Finset SeriesFields IterPuiseux

variable {n b : ℕ}

/-- The values of the lower entries on natural indices (`0` off the lower triangle). -/
noncomputable def natVal (ω : LowerPos n → Fin b → ℚ) (i j : ℕ) : Fin b → ℚ :=
  if h : j ≤ i ∧ i < n then ω (LowerPos.mk ⟨i, h.2⟩ ⟨j, by omega⟩ (Fin.mk_le_mk.2 h.1)) else 0

/-- The values on natural indices at a lower position. -/
theorem natVal_mk (ω : LowerPos n → Fin b → ℚ) (i j : Fin n) (h : j ≤ i) :
    natVal ω i j = ω (LowerPos.mk i j h) := by
  simp only [natVal, Fin.is_lt, and_true, show (j : ℕ) ≤ i from h, ↓reduceDIte]

/-- **The rotation value at a position of `R(g)`.** -/
noncomputable def rotPosVal (ω : LowerPos n → Fin b → ℚ) (e : LowerPos n) : Fin b → ℚ :=
  rotVal n (natVal ω) (n - 1 - e.row) (n - 1 - e.col)

/-- A valued target with strictly Monge values is a strictly Monge target. -/
theorem isMongeTarget_of_valued {ω : LowerPos n → Fin b → ℚ}
    {g : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hg : IsValuedTarget ω g)
    (hM : IsStrictMonge ω) : IsMongeTarget (val b) g where
  zero _ _ h := hg.1 _ _ h
  ne_zero r c h := (hg.2 (LowerPos.mk r c h)).1
  monge i j k l hjl hli hik := by
    have e1 := hg.2 (LowerPos.mk i j (hjl.le.trans hli))
    have e2 := hg.2 (LowerPos.mk k l (hli.trans hik.le))
    have e3 := hg.2 (LowerPos.mk i l hli)
    have e4 := hg.2 (LowerPos.mk k j ((hjl.le.trans hli).trans hik.le))
    simp only [LowerPos.row_mk, LowerPos.col_mk] at e1 e2 e3 e4
    rw [val_of_ne_zero b e1.1, val_of_ne_zero b e2.1, val_of_ne_zero b e3.1,
      val_of_ne_zero b e4.1, e1.2, e2.2, e3.2, e4.2, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_lt_coe]
    exact hM i j k l hjl hli hik

/-- **The cancellation of the two increasing matchings**: the columns `y ≥ x` agree, the columns
`y < x` give the sum in the rotation value. -/
theorem sum_succAbove_sub {V : Type*} [AddCommGroup V] (f : ℕ → ℕ → V) (r : ℕ) {k : ℕ}
    (x : Fin (k + 1)) :
    ∑ y : Fin k, f (r + (x.succAbove y : ℕ)) y - ∑ y : Fin k, f (r + 1 + y) y =
      ∑ m ∈ Ico r (r + x), (f m (m - r) - f (m + 1) (m - r)) := by
  rw [← sum_sub_distrib]
  have e : ∀ y : Fin k, f (r + (x.succAbove y : ℕ)) y - f (r + 1 + y) y =
      if (y : ℕ) < x then f (r + y) y - f (r + y + 1) y else 0 := by
    intro y
    rw [Fin.succAbove]
    split_ifs with h1 h2 h2
    · simp [add_assoc, add_comm 1]
    · exact absurd (Fin.lt_def.1 h1) h2
    · exact absurd (Fin.lt_def.2 h2) h1
    · simp [add_assoc, add_comm 1]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun y => if y < (x : ℕ) then f (r + y) y - f (r + y + 1) y
    else 0) k, ← sum_filter, sum_Ico_eq_sum_range]
  have hx : (range k).filter (· < (x : ℕ)) = range x := by
    ext y; simp only [mem_filter, mem_range]; have := x.is_lt; omega
  rw [hx, add_tsub_cancel_left]
  refine sum_congr rfl fun y _ => ?_
  simp [add_tsub_cancel_left]

/-- The entries of `R(g) = P_{w₀} W P_{w₀} D` for diagonal `D`. -/
theorem rotTarget_apply {Q : Type*} [Ring Q] {W D : Matrix (Fin n) (Fin n) Q}
    (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) (i j : Fin n) :
    rotTarget W D i j = W i.rev j.rev * D j j := by
  rw [rotTarget, mul_diag_apply hD, rev_conj_apply]

/-- **The rotated target is valued by the rotation values**: for `W = U⁻¹` upper unitriangular
killing the corners of `g` and `D = D_g`, every lower entry of `R(g) = P_{w₀} W P_{w₀} D` is
nonzero with value `rotPosVal ω`. -/
theorem rotTarget_valued {ω : LowerPos n → Fin b → ℚ}
    {g W D : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hg : IsValuedTarget ω g)
    (hM : IsStrictMonge ω) (hW : IsUpperUni W)
    (hWg : ∀ r c : Fin n, c.val + r.val + 1 < n → (W * g) r c = 0)
    (hD : ∀ r c : Fin n, r ≠ c → D r c = 0) (hDd : ∀ k, D k k = g k k) :
    IsValuedTarget (rotPosVal ω) (rotTarget W D) := by
  have hT := isMongeTarget_of_valued hg hM
  refine ⟨fun r c h => (rotTarget_lower hW hD).1 r c h, fun e => ?_⟩
  rw [rotTarget_apply hD, hDd]
  have hce := Fin.le_def.1 e.col_le_row
  set r := e.row.rev with hr
  set s := e.col.rev with hs
  have hrv : r.val = n - 1 - e.row.val := by rw [hr, Fin.val_rev]; omega
  have hsv : s.val = n - 1 - e.col.val := by rw [hs, Fin.val_rev]; omega
  have hk : r.val + (n - 1 - r.val) + 1 = n := by omega
  set x : Fin (n - 1 - r.val + 1) := ⟨s.val - r.val, by omega⟩
  obtain ⟨hne, hval⟩ := val_invU_row hT r hk (fun z hz => hW.1 r z hz) (hW.2 r)
    (fun c hc => hWg r c (by omega)) x
  have hRx : rowsFrom r hk x = s := Fin.ext (by simp only [rowsFrom, x]; omega)
  rw [hRx] at hne hval
  have hv : ∀ (i j : Fin n), j ≤ i →
      val b (g i j) = ((toLex (natVal ω i j) : Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) := by
    intro i j h
    have := hg.2 (LowerPos.mk i j h)
    simp only [LowerPos.row_mk, LowerPos.col_mk] at this
    rw [val_of_ne_zero b this.1, this.2, natVal_mk]
  have hA : ∑ y : Fin (n - 1 - r.val), val b (g (rowsFrom r hk y.succ) (colsTo (by omega)
      y.castSucc)) = ((∑ y : Fin (n - 1 - r.val), toLex (natVal ω (r.val + 1 + y) y) :
        Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) := by
    rw [WithTop.coe_sum]
    refine sum_congr rfl fun y _ => ?_
    have hle : (colsTo (by omega) y.castSucc : Fin n) ≤ rowsFrom r hk y.succ := by
      simp only [rowsFrom, colsTo, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hv _ _ hle]
    congr 3
    simp only [rowsFrom, Fin.val_succ]; omega
  have hB : ∑ y : Fin (n - 1 - r.val), val b (g (rowsFrom r hk (x.succAbove y)) (colsTo
      (by omega) y.castSucc)) = ((∑ y : Fin (n - 1 - r.val),
        toLex (natVal ω (r.val + (x.succAbove y : ℕ)) y) :
        Lex (Fin b → ℚ)) : WithTop (Lex (Fin b → ℚ))) := by
    rw [WithTop.coe_sum]
    refine sum_congr rfl fun y _ => ?_
    have := le_succAbove_val x y
    have hle : (colsTo (by omega) y.castSucc : Fin n) ≤ rowsFrom r hk (x.succAbove y) := by
      simp only [rowsFrom, colsTo, Fin.le_def, Fin.val_castSucc]
      omega
    rw [hv _ _ hle]
    rfl
  rw [hA, hB, val_of_ne_zero b hne, ← WithTop.coe_add, WithTop.coe_inj] at hval
  have h3 : valVec b (W r s) = ∑ y : Fin (n - 1 - r.val), natVal ω (r.val + (x.succAbove y : ℕ)) y
      - ∑ y : Fin (n - 1 - r.val), natVal ω (r.val + 1 + y) y :=
    eq_sub_of_add_eq hval
  have hgc := hg.2 (LowerPos.mk e.col e.col le_rfl)
  simp only [LowerPos.row_mk, LowerPos.col_mk] at hgc
  refine ⟨mul_ne_zero hne hgc.1, ?_⟩
  rw [valVec_mul b hne hgc.1, h3, hgc.2, sum_succAbove_sub, rotPosVal, rotVal,
    ← natVal_mk ω e.col e.col le_rfl, add_comm]
  have e1 : n - 1 - (n - 1 - e.col.val) = e.col.val := by omega
  have e2 : r.val + x.val = n - 1 - e.col.val := by simp only [x]; omega
  rw [e1, e2, hrv]

/-- The values on natural indices `j ≤ i < n`. -/
theorem natVal_eq (ω : LowerPos n → Fin b → ℚ) {i j : ℕ} (h : j ≤ i) (hi : i < n) :
    natVal ω i j = ω (LowerPos.mk ⟨i, hi⟩ ⟨j, by omega⟩ (Fin.mk_le_mk.2 h)) := by
  simp only [natVal, h, hi, and_self, ↓reduceDIte]

/-- **(2.46) for `R(g)`**: the rotation values are strictly Monge. -/
theorem rotPosVal_strictMonge {ω : LowerPos n → Fin b → ℚ} (hM : IsStrictMonge ω) :
    IsStrictMonge (rotPosVal ω) := by
  set Ω : ℕ → ℕ → Lex (Fin b → ℚ) := fun i j => toLex (natVal ω i j) with hΩdef
  have hΩ : StrictMongeNat n Ω := by
    intro i j k l hjl hli hik hkn
    have h := hM ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hkn⟩ ⟨l, by omega⟩ (Fin.mk_lt_mk.2 hjl)
      (Fin.mk_le_mk.2 hli) (Fin.mk_lt_mk.2 hik)
    simp only [hΩdef]
    rw [natVal_eq ω (by omega) (by omega), natVal_eq ω (by omega) (by omega),
      natVal_eq ω (by omega) (by omega), natVal_eq ω (by omega) (by omega)]
    exact h
  intro i j k l hjl hli hik
  rw [Fin.lt_def] at hjl hik
  rw [Fin.le_def] at hli
  have h := rotVal_monge hΩ (r₁ := n - 1 - i) (r₂ := n - 1 - k) (s₁ := n - 1 - j)
    (s₂ := n - 1 - l) (by omega) (by omega) (by omega) (by omega)
  exact h

/-- The rotation values `ρ_{rs}` lie in the span of the values of `R(g)`. -/
theorem rotVal_mem_span (ω : LowerPos n → Fin b → ℚ) {r s : ℕ} (hrs : r ≤ s) (hs : s < n) :
    rotVal n (natVal ω) r s ∈ Submodule.span ℚ (Set.range (rotPosVal ω)) := by
  refine Submodule.subset_span ⟨LowerPos.mk ⟨n - 1 - r, by omega⟩ ⟨n - 1 - s, by omega⟩
    (Fin.mk_le_mk.2 (by omega)), ?_⟩
  simp only [rotPosVal, LowerPos.row_mk, LowerPos.col_mk]
  rw [show n - 1 - (n - 1 - r) = r by omega, show n - 1 - (n - 1 - s) = s by omega]

/-- Every value `ω_{j+d, j}` lies in the span of the values of `R(g)`. -/
theorem natVal_mem_span (ω : LowerPos n → Fin b → ℚ) (j : ℕ) :
    ∀ d : ℕ, j + d < n → natVal ω (j + d) j ∈ Submodule.span ℚ (Set.range (rotPosVal ω))
  | 0, h => by
    have := rotVal_mem_span ω (r := n - 1 - j) le_rfl (by omega)
    rwa [rotVal_diag, show n - 1 - (n - 1 - j) = j by omega] at this
  | d + 1, h => by
    have ih := natVal_mem_span ω j d (by omega)
    have e := rotVal_vertical n (natVal ω) (Nat.le_add_right j d)
    rw [show j + (d + 1) = j + d + 1 by omega,
      show natVal ω (j + d + 1) j = natVal ω (j + d) j - (natVal ω (j + d) j -
        natVal ω (j + d + 1) j) by abel, e]
    refine Submodule.sub_mem _ ih (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_)
      (Submodule.sub_mem _ ?_ ?_)) <;> exact rotVal_mem_span ω (by omega) (by omega)

/-- **The rotation values are linearly independent**: the diagonal values and every vertical
difference of `ω` are recovered from them, so they span the span of `ω`. -/
theorem rotPosVal_linearIndependent {ω : LowerPos n → Fin b → ℚ}
    (hω : LinearIndependent ℚ ω) : LinearIndependent ℚ (rotPosVal ω) := by
  rw [linearIndependent_iff_card_le_finrank_span]
  rw [linearIndependent_iff_card_eq_finrank_span] at hω
  rw [hω]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨e, rfl⟩
  have h := natVal_mem_span ω e.col (e.row - e.col) (by have := Fin.le_def.1 e.col_le_row; omega)
  rwa [show (e.col : ℕ) + (e.row - e.col) = e.row by have := Fin.le_def.1 e.col_le_row; omega,
    natVal_mk ω e.row e.col e.col_le_row] at h

end Counting
