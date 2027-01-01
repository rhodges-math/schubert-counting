module

public import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon

/-!
# Kernel bases from the reduced echelon form

Let `R` be in reduced echelon form on all `n` columns (`EchInv R m n r pc`). The pivot columns
are recovered from `R` itself: the leading column of row `k < r` is `pc k`
(`FPLinearAlgebra.leadCol_eq`), and the row whose pivot lies in column `b` is
`FPLinearAlgebra.pivAt R n r b` (`r` if there is none: `b` is free). A vector solves the
homogeneous system exactly when each pivot coordinate is minus the combination of the free
coordinates in its row (`FPLinearAlgebra.rowsKill_iff`). For every free column `f` the vector
`FPLinearAlgebra.kerVec R n r f` (`1` at `f`, `-R k f` at `pc k`, `0` elsewhere) is a solution,
every solution is the combination of these vectors with its free coordinates as coefficients,
and there are `n - r` free columns.

## Main definitions

* `FPLinearAlgebra.leadCol`, `FPLinearAlgebra.pivAt`, `FPLinearAlgebra.kerVec`.

## Main results

* `FPLinearAlgebra.rowsKill_iff`: the solutions of a reduced echelon system.
* `FPLinearAlgebra.rowsKill_kerVec`, `FPLinearAlgebra.eq_sum_kerVec`,
  `FPLinearAlgebra.card_free`: a basis of the kernel.
-/

@[expose] public section

namespace FPLinearAlgebra

open LinearProgramming Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- The first column of row `k` with a nonzero entry, or `n`. -/
def leadCol (R : ℕ → ℕ → K) (n k : ℕ) : ℕ := firstIdx (fun b => R k b ≠ 0) n

/-- The first row below `r` whose leading column is `b`, or `r`. -/
def pivAt (R : ℕ → ℕ → K) (n r b : ℕ) : ℕ := firstIdx (fun k => leadCol R n k = b) r

/-- The kernel vector of the free column `f`. -/
def kerVec (R : ℕ → ℕ → K) (n r f : ℕ) (b : ℕ) : K :=
  if b = f then 1 else if pivAt R n r b < r then -R (pivAt R n r b) f else 0

variable {R : ℕ → ℕ → K} {m n r : ℕ} {pc : ℕ → ℕ}

/-- The leading column of a pivot row is its pivot column. -/
theorem leadCol_eq (h : EchInv R m n r pc) {k : ℕ} (hk : k < r) : leadCol R n k = pc k := by
  refine firstIdx_eq_of (h.pc_lt k hk).le (fun b hb => not_not.mpr (h.lead k hk b hb)) ?_
  intro _
  rw [h.unit k hk k (by have := h.r_le; omega), ite_eq_left rfl]
  exact one_ne_zero

omit [DecidableEq K] in
/-- Pivot columns are distinct. -/
theorem pc_inj (h : EchInv R m n r pc) {k l : ℕ} (hk : k < r) (hl : l < r)
    (he : pc k = pc l) : k = l := by
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have := h.pc_mono k l hkl hl; omega
  · exact hkl
  · have := h.pc_mono l k hkl hk; omega

/-- The row with pivot column `pc k` is `k`. -/
theorem pivAt_pc (h : EchInv R m n r pc) {k : ℕ} (hk : k < r) : pivAt R n r (pc k) = k :=
  firstIdx_eq_of hk.le (fun l hl he => by
    rw [leadCol_eq h (by omega)] at he
    have := pc_inj h (by omega) hk he
    omega) fun _ => leadCol_eq h hk

/-- A column with a pivot row is that row's pivot column. -/
theorem pc_pivAt (h : EchInv R m n r pc) {b : ℕ} (hb : pivAt R n r b < r) :
    pc (pivAt R n r b) = b := by
  have := firstIdx_spec (p := fun k => leadCol R n k = b) hb
  rw [← leadCol_eq h hb]
  exact this

/-- A column is free exactly when no pivot column equals it. -/
theorem pivAt_eq_iff (h : EchInv R m n r pc) (b : ℕ) :
    pivAt R n r b = r ↔ ∀ k < r, pc k ≠ b := by
  constructor
  · intro hb k hk he
    have := pivAt_pc h hk
    rw [he, hb] at this
    omega
  · intro hb
    refine firstIdx_eq_of le_rfl (fun k hk he => hb k hk ?_) fun h' => absurd h' (lt_irrefl r)
    rwa [leadCol_eq h hk] at he

/-- The free columns below `n`. -/
def freeCols (R : ℕ → ℕ → K) (n r : ℕ) : Finset ℕ := (range n).filter fun b => pivAt R n r b = r

/-- **A pivot row splits** into its pivot coordinate and its free coordinates. -/
theorem rowSum_split (h : EchInv R m n r pc) {k : ℕ} (hk : k < r) (x : ℕ → K) :
    ∑ b ∈ range n, R k b * x b = x (pc k) + ∑ b ∈ freeCols R n r, R k b * x b := by
  have hkm : k < m := by have := h.r_le; omega
  rw [← Finset.sum_filter_add_sum_filter_not (range n) (fun b => pivAt R n r b = r)]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single (pc k)]
  · rw [h.unit k hk k hkm, ite_eq_left rfl, one_mul]
  · intro b hb hbk
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hlt : pivAt R n r b < r := lt_of_le_of_ne firstIdx_le hb.2
    have hpb := pc_pivAt h hlt
    rw [← hpb, h.unit _ hlt k hkm, ite_eq_right (by intro he; apply hbk; rw [← hpb, he]),
      zero_mul]
  · intro hn
    exfalso
    apply hn
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨h.pc_lt k hk, ?_⟩
    rw [pivAt_pc h hk]
    omega

/-- **The solutions of a reduced echelon system.** -/
theorem rowsKill_iff (h : EchInv R m n r pc) (x : ℕ → K) :
    RowsKill R m n x ↔ ∀ k < r, x (pc k) = -∑ b ∈ freeCols R n r, R k b * x b := by
  constructor
  · intro hx k hk
    have := hx k (by have := h.r_le; omega)
    rw [rowSum_split h hk] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro hx a ha
    rcases Nat.lt_or_ge a r with har | har
    · rw [rowSum_split h har, hx a har, neg_add_cancel]
    · exact Finset.sum_eq_zero fun b hb => by
        rw [h.low a har ha b (Finset.mem_range.mp hb), zero_mul]

/-- On the free columns, the kernel vector of `f` is the indicator of `f`. -/
theorem kerVec_free {f b : ℕ} (hb : pivAt R n r b = r) :
    kerVec R n r f b = if b = f then 1 else 0 := by
  unfold kerVec
  split_ifs <;> first | rfl | omega

/-- **The kernel vector of a free column solves the system.** -/
theorem rowsKill_kerVec (h : EchInv R m n r pc) {f : ℕ} (hf : f ∈ freeCols R n r) :
    RowsKill R m n (kerVec R n r f) := by
  rw [rowsKill_iff h]
  intro k hk
  have hfk : pc k ≠ f := by
    have := (Finset.mem_filter.mp hf).2
    exact (pivAt_eq_iff h f).mp this k hk
  have h1 : kerVec R n r f (pc k) = -R k f := by
    unfold kerVec
    rw [ite_eq_right hfk, pivAt_pc h hk, ite_eq_left hk]
  rw [h1, Finset.sum_eq_single f]
  · rw [kerVec, ite_eq_left rfl, mul_one]
  · intro b hb hbf
    rw [kerVec_free (Finset.mem_filter.mp hb).2, ite_eq_right hbf, mul_zero]
  · intro hn; exact absurd hf hn

/-- **Every solution is the combination of the kernel vectors** with its free coordinates. -/
theorem eq_sum_kerVec (h : EchInv R m n r pc) {x : ℕ → K} (hx : RowsKill R m n x) (b : ℕ) :
    b < n → x b = ∑ f ∈ freeCols R n r, x f * kerVec R n r f b := by
  intro hbn
  by_cases hb : pivAt R n r b = r
  · rw [Finset.sum_eq_single b]
    · rw [kerVec_free hb, ite_eq_left rfl, mul_one]
    · intro f _ hfb
      rw [kerVec_free hb, ite_eq_right (Ne.symm hfb), mul_zero]
    · intro hn
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbn, hb⟩) hn
  · have hlt : pivAt R n r b < r := lt_of_le_of_ne firstIdx_le hb
    have hpb := pc_pivAt h hlt
    conv_lhs => rw [← hpb]
    rw [(rowsKill_iff h x).mp hx _ hlt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hbf : b ≠ f := by
      intro he
      rw [he] at hb
      exact hb (Finset.mem_filter.mp hf).2
    rw [kerVec, ite_eq_right hbf, ite_eq_left hlt]
    ring

/-- **There are `n - r` free columns.** -/
theorem card_free (h : EchInv R m n r pc) : (freeCols R n r).card = n - r := by
  have hpiv : ((range n).filter fun b => ¬ pivAt R n r b = r) = (range r).image pc := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, hb⟩
      have hlt : pivAt R n r b < r := lt_of_le_of_ne firstIdx_le hb
      exact ⟨_, hlt, pc_pivAt h hlt⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨h.pc_lt k hk, by rw [pivAt_pc h hk]; omega⟩
  have hcard : ((range r).image pc).card = r := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl he
    exact pc_inj h (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) he
  have := Finset.card_filter_add_card_filter_not (s := range n)
    (p := fun b => pivAt R n r b = r)
  rw [hpiv, hcard, Finset.card_range] at this
  unfold freeCols
  omega

end FPLinearAlgebra
