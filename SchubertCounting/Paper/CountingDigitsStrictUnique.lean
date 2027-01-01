module

public import SchubertCounting.Paper.CountingDigitsStrict

/-!
# Uniqueness of the strictly normalized basis

For a lower unitriangular basis `L° D_0` of a lattice `W` (`D_0 = diag(π^{d_i})`):

* `IsStrictBasis.coeff_lt`: a vector of `W` vanishing before `i` has coordinate `i` in
  `π^{d_i}𝒪` (successive elimination), so the lattice determines each `d_i`
  (`IsStrictBasis.dd_eq`);
* `IsStrictBasis.unique`: two strictly normalized bases cannot have columns with the same index
  `j` that first differ in row `i`, since their difference would be a lattice vector zero before
  `i` with coordinate `i` of order less than `d_i`; thus the strictly normalized basis is unique.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- The coordinate `m` of `L° D_0 v` when `v` vanishes before `m`. -/
theorem strict_mulVec_apply {Lc : Matrix (Fin s) (Fin s) (Laur D)} {dd : Fin s → ℤ}
    (hU : ∀ i j, i < j → Lc i j = 0) (h1 : ∀ i, Lc i i = 1) {v : Fin s → Laur D} {m : Fin s}
    (hv : ∀ j < m, v j = 0) :
    ((Lc * diagonal fun i => piPow (dd i)) *ᵥ v) m = piPow (dd m) * v m := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m]
  · rw [mul_diagonal, h1, one_mul]
  · intro j _ hjm
    rcases lt_or_gt_of_ne hjm with h | h
    · rw [hv j h, mul_zero]
    · rw [mul_diagonal, hU m j h, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- **The lattice determines the cutoffs**: if `L° D_0` is a lower unitriangular basis
of `W`, a vector of `W` vanishing before `i` has coordinate `i` in `π^{d_i}𝒪`. -/
theorem IsStrictBasis.coeff_lt {W : Set (Fin s → Laur D)} {Lc : Matrix (Fin s) (Fin s) (Laur D)}
    {dd : Fin s → ℤ} (h : IsStrictBasis W Lc dd) {x : Fin s → Laur D} (hx : x ∈ W) {i : Fin s}
    (hx0 : ∀ m < i, x m = 0) : ∀ t < dd i, coeffL (x i) t = 0 := by
  rw [← h.1] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hv0 : ∀ n : ℕ, ∀ m : Fin s, m.val < n → m < i → v m = 0 := by
    intro n
    induction n with
    | zero => exact fun m hm => absurd hm (Nat.not_lt_zero _)
    | succ n ih =>
      intro m hm hmi
      have e := hx0 m hmi
      rw [strict_mulVec_apply h.2.1 h.2.2.1 fun j hj =>
        ih j (by rw [Fin.lt_def] at hj; omega) (hj.trans hmi)] at e
      exact (mul_eq_zero.1 e).resolve_left (piPow_ne_zero' _)
  intro t ht
  rw [strict_mulVec_apply h.2.1 h.2.2.1 fun j hj => hv0 _ j j.2 hj, coeffL_piPow_mul]
  exact hv i _ (by omega)

/-- The column `j` of `L° D_0` lies in `W`, vanishes before `j` and has coordinate `j` equal to
`π^{d_j}`. -/
theorem IsStrictBasis.col_mem {W : Set (Fin s → Laur D)} {Lc : Matrix (Fin s) (Fin s) (Laur D)}
    {dd : Fin s → ℤ} (h : IsStrictBasis W Lc dd) (j : Fin s) :
    (fun m => Lc m j * piPow (dd j)) ∈ W := by
  rw [← h.1]
  refine ⟨Pi.single j 1, fun c => ?_, ?_⟩
  · by_cases hc : c = j
    · subst hc; rw [Pi.single_eq_same]; exact isIntL_one
    · rw [Pi.single_eq_of_ne hc]; exact isIntL_zero
  · funext m; rw [mulVec_single_apply, mul_one, mul_diagonal]

/-- **The lattice determines each `d_i`.** -/
theorem IsStrictBasis.dd_eq {W : Set (Fin s → Laur D)} {Lc Lc' : Matrix (Fin s) (Fin s) (Laur D)}
    {dd dd' : Fin s → ℤ} (h : IsStrictBasis W Lc dd) (h' : IsStrictBasis W Lc' dd') : dd = dd' := by
  have key : ∀ {Lc Lc' : Matrix (Fin s) (Fin s) (Laur D)} {dd dd' : Fin s → ℤ},
      IsStrictBasis W Lc dd → IsStrictBasis W Lc' dd' → ∀ i, dd i ≤ dd' i := by
    intro Lc Lc' dd dd' h h' i
    by_contra hlt
    have := h.coeff_lt (h'.col_mem i) (fun m hm => by simp only [h'.2.1 m i hm, zero_mul])
      (dd' i) (not_le.1 hlt)
    rw [h'.2.2.1, one_mul, coeffL_piPow, ite_eq_left rfl] at this
    exact one_ne_zero this
  funext i
  exact le_antisymm (key h h' i) (key h' h i)

/-- **Uniqueness of the strictly normalized basis.** -/
theorem IsStrictBasis.unique {W : Set (Fin s → Laur D)} {Lc Lc' : Matrix (Fin s) (Fin s) (Laur D)}
    {dd dd' : Fin s → ℤ} (h : IsStrictBasis W Lc dd) (h' : IsStrictBasis W Lc' dd') :
    dd = dd' ∧ Lc = Lc' := by
  obtain rfl := h.dd_eq h'
  refine ⟨rfl, ?_⟩
  have hR : IsRClosed W := h.1 ▸ isRClosed_latOf _
  refine Matrix.ext fun m j => ?_
  set u : Fin s → Laur D := fun m => Lc m j * piPow (dd j) - Lc' m j * piPow (dd j)
  have hu : u ∈ W := by
    have := hR.sub_rMul (h.col_mem j) (h'.col_mem j) isIntL_one
    convert this using 1
    funext m; simp only [u, rMul, mul_one, Pi.sub_apply]
  have hu0 : ∀ n : ℕ, ∀ m : Fin s, m.val < n → u m = 0 := by
    intro n
    induction n with
    | zero => exact fun m hm => absurd hm (Nat.not_lt_zero _)
    | succ n ih =>
      intro m hm
      rcases lt_trichotomy m j with hmj | rfl | hjm
      · simp only [u, h.2.1 m j hmj, h'.2.1 m j hmj, zero_mul, sub_self]
      · simp only [u, h.2.2.1, h'.2.2.1, sub_self]
      · refine laur_ext fun t => ?_
        rw [coeffL_zero]
        by_cases ht : t < dd m
        · exact h.coeff_lt hu (fun m' hm' => ih m' (by rw [Fin.lt_def] at hm'; omega)) t ht
        · simp only [u, coeffL_sub, coeffL_mul_piPow]
          rw [h.2.2.2 m j hjm _ (by omega), h'.2.2.2 m j hjm _ (by omega), sub_self]
  have := hu0 _ m m.2
  simp only [u, sub_eq_zero] at this
  exact mul_right_cancel₀ (piPow_ne_zero' _) this

end Counting
