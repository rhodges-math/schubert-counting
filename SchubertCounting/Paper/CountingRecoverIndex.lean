module

public import SchubertCounting.Paper.CountingRecoverOpt

/-!
# Numbering positions and coordinates

The lower position `(i, j)` (zero-based) is numbered `t = i n + j < n²`
(`Counting.VecVer.pidx`); the numbers of positions are the `t < n²` with `t mod n ≤ t div n`.
In these numbers:
* the index of a position in the order of §2.6 is the number of smaller valid numbers
  (`Counting.VecVer.posIdx_val`);
* the index of a coordinate of (6.18) is the number of valid numbers with a smaller sort key
  (`Counting.VecVer.coordIso_symm_val`);
* the integer column `Ω` of the parameter costs is a sum over valid numbers
  (`Counting.VecVer.omegaZ_eq`), and `Ω` at the position with index `k` is `Counting.VecVer.omegaI`
  (`Counting.VecVer.omegaI_eq`).
These are the forms in which the verifier of an integer vector computes them.
-/

@[expose] public section

namespace Counting.VecVer

open Finset

variable {n : ℕ}

/-- The index in a finite linear order: the number of smaller elements. -/
theorem orderIso_val {α : Type*} [Fintype α] [LinearOrder α] {m : ℕ} (f : α ≃o Fin m) (a : α) :
    (f a).val = (univ.filter (· < a)).card := by
  classical
  have h : (univ.filter (· < a)).card = (univ.filter (· < f a)).card := by
    apply Finset.card_bij (fun b _ => f b)
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact f.lt_iff_lt.2 hb
    · intro b _ c _ hbc
      exact f.injective hbc
    · intro c hc
      refine ⟨f.symm c, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      simpa using f.symm.lt_iff_lt.2 hc
  have h2 : (univ.filter (· < f a) : Finset (Fin m)) = Iio (f a) := by ext; simp
  rw [h, h2, Fin.card_Iio]

/-- Comparison of `a n + c` with `c < n`: by `a`, then by `c`. -/
theorem mul_add_lt_iff {a b c c' : ℕ} (hc : c < n) (hc' : c' < n) :
    a * n + c < b * n + c' ↔ a < b ∨ (a = b ∧ c < c') := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (b + 1) * n ≤ a * n := Nat.mul_le_mul_right n hab
      nlinarith
  · rintro (h | ⟨rfl, h⟩)
    · have : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n h
      nlinarith
    · omega

/-- Equality of `a n + c` with `c < n`. -/
theorem mul_add_eq_iff {a b c c' : ℕ} (hc : c < n) (hc' : c' < n) :
    a * n + c = b * n + c' ↔ a = b ∧ c = c' := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · have := (mul_add_lt_iff (a := a) (b := b) hc hc').2 (Or.inl hab); omega
    · exact ⟨rfl, by omega⟩
    · have := (mul_add_lt_iff (a := b) (b := a) hc' hc).2 (Or.inl hab); omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The number `i n + j` of the position `(i, j)`. -/
def pidx (e : LowerPos n) : ℕ := e.row.val * n + e.col.val

/-- The numbers of positions: `t mod n ≤ t div n`. -/
def PV (n t : ℕ) : Prop := t % n ≤ t / n

/-- Validity of a number is decidable. -/
instance (n t : ℕ) : Decidable (PV n t) := inferInstanceAs (Decidable (_ ≤ _))

/-- The row of a numbered position. -/
theorem pidx_div (e : LowerPos n) : pidx e / n = e.row.val := by
  have h := e.col.isLt
  rw [pidx, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

/-- The column of a numbered position. -/
theorem pidx_mod (e : LowerPos n) : pidx e % n = e.col.val := by
  rw [pidx, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e.col.isLt]

/-- Positions are numbered below `n²`. -/
theorem pidx_lt (e : LowerPos n) : pidx e < n * n := by
  have h1 := e.row.isLt
  have h2 := e.col.isLt
  have : (e.row.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
  unfold pidx
  nlinarith

/-- The number of a position is valid. -/
theorem pv_pidx (e : LowerPos n) : PV n (pidx e) := by
  unfold PV
  rw [pidx_div, pidx_mod]
  exact e.col_le_row

/-- The numbering is strictly increasing. -/
theorem pidx_lt_iff {e e' : LowerPos n} : pidx e < pidx e' ↔ e < e' := by
  rw [LowerPos.lt_iff, pidx, pidx, mul_add_lt_iff e.col.isLt e'.col.isLt, Fin.lt_def,
    Fin.lt_def, Fin.ext_iff]

/-- The numbering is injective. -/
theorem pidx_injective : Function.Injective (pidx (n := n)) := fun e e' h => by
  rcases lt_trichotomy e e' with h' | h' | h'
  · exact absurd h (ne_of_lt (pidx_lt_iff.2 h'))
  · exact h'
  · exact absurd h (ne_of_gt (pidx_lt_iff.2 h'))

/-- The position with a valid number. -/
def posOf (t : ℕ) (ht : t < n * n) (hv : PV n t) : LowerPos n :=
  ⟨(⟨t / n, Nat.div_lt_of_lt_mul ht⟩, ⟨t % n, Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h)⟩), hv⟩

/-- The number of the position with a valid number. -/
theorem pidx_posOf (t : ℕ) (ht : t < n * n) (hv : PV n t) : pidx (posOf t ht hv) = t := by
  simp only [pidx, posOf, LowerPos.row, LowerPos.col]
  exact Nat.div_add_mod' t n

/-- The numbers of positions are the valid numbers below `n²`. -/
theorem image_pidx : univ.image (pidx (n := n)) = (range (n * n)).filter (PV n) := by
  ext t
  simp only [mem_image, mem_univ, true_and, mem_filter, mem_range]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨pidx_lt e, pv_pidx e⟩
  · rintro ⟨ht, hv⟩
    exact ⟨posOf t ht hv, pidx_posOf t ht hv⟩

/-- **Sums over positions** as sums over their numbers. -/
theorem sum_pidx {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ e : LowerPos n, g (pidx e) = ∑ t ∈ range (n * n), if PV n t then g t else 0 := by
  rw [← sum_filter, ← image_pidx, sum_image fun e _ e' _ h => pidx_injective h]

/-- The number of valid numbers below `t`. -/
def prk (n t : ℕ) : ℕ := ((range (n * n)).filter fun t' => PV n t' ∧ t' < t).card

/-- **The index of a position** is the number of valid numbers below its number. -/
theorem posIdx_val (e : LowerPos n) : (posIdx n e).val = prk n (pidx e) := by
  rw [orderIso_val, card_filter, prk, card_filter]
  have h := sum_pidx (n := n) (fun t => if t < pidx e then 1 else 0)
  simp only [pidx_lt_iff] at h
  rw [h]
  exact sum_congr rfl fun t _ => by simp only [ite_and]

/-- The sort key of a numbered coordinate of (6.18): diagonal last, then by column, then by
decreasing row. -/
def ckey (n t : ℕ) : ℕ := ((if t / n = t % n then 1 else 0) * n + t % n) * n + (n - 1 - t / n)

/-- The order of coordinates is the order of their numeric keys. -/
theorem ckey_lt_iff (p q : LowerPos n) :
    WeightCoord.ofPos p < WeightCoord.ofPos q ↔ ckey n (pidx p) < ckey n (pidx q) := by
  rw [coordKey_lt_iff]
  have hp := p.row.isLt
  have hq := q.row.isLt
  have hpc := p.col.isLt
  have hqc := q.col.isLt
  simp only [ckey, pidx_div, pidx_mod, coordKey, WeightCoord.row_ofPos, WeightCoord.col_ofPos,
    Prod.Lex.toLex_lt_toLex]
  rw [mul_add_lt_iff (n := n) (by omega) (by omega), mul_add_lt_iff (n := n) hpc hqc,
    mul_add_eq_iff (n := n) hpc hqc]
  have key : n - (p.row : ℕ) < n - q.row ↔ n - 1 - (p.row : ℕ) < n - 1 - q.row := by omega
  rw [key]
  tauto

/-- The number of valid numbers with a smaller key. -/
def crk (n t : ℕ) : ℕ := ((range (n * n)).filter fun t' => PV n t' ∧ ckey n t' < ckey n t).card

/-- **The index of a coordinate** of (6.18). -/
theorem coordIso_symm_val (e : LowerPos n) :
    ((coordIso n).symm (WeightCoord.ofPos e)).val = crk n (pidx e) := by
  rw [orderIso_val, card_filter, crk, card_filter]
  change (∑ q : LowerPos n,
    if WeightCoord.ofPos q < WeightCoord.ofPos e then 1 else 0) = _
  simp_rw [ckey_lt_iff]
  rw [sum_pidx (fun t => if ckey n t < ckey n (pidx e) then 1 else 0)]
  exact sum_congr rfl fun t _ => by simp only [ite_and]

/-- `Ω` at the position with number `t`, as a sum over numbered coordinates. -/
noncomputable def omegaP (n t : ℕ) : ℤ :=
  ∑ t' ∈ range (n * n), if PV n t' ∧ t' % n = t % n ∧ t' / n ≤ t / n then
    vecRadix n ^ (numLower n - 1 - crk n t') else 0

/-- **`Ω` in numbers.** -/
theorem omegaZ_eq (e : LowerPos n) : omegaZ n e = omegaP n (pidx e) := by
  let F : WeightCoord n → ℤ := fun q =>
    (if (LowerPos.col q).val = e.col.val ∧ (LowerPos.row q).val ≤ e.row.val then 1 else 0) *
      vecRadix n ^ (numLower n - 1 - ((coordIso n).symm q).val)
  have h1 : omegaZ n e = ∑ t, F (coordIso n t) := by
    simp only [omegaZ, F, OrderIso.symm_apply_apply]
  have h2 : ∑ t, F (coordIso n t) = ∑ q : LowerPos n, F (WeightCoord.ofPos q) :=
    Equiv.sum_comp (coordIso n).toEquiv F
  have h3 := sum_pidx (n := n) (fun t =>
    (if t % n = e.col.val ∧ t / n ≤ e.row.val then (1 : ℤ) else 0) *
      vecRadix n ^ (numLower n - 1 - crk n t))
  rw [h1, h2, omegaP, pidx_div, pidx_mod]
  refine (sum_congr rfl fun q _ => ?_).trans (h3.trans (sum_congr rfl fun t _ => ?_))
  · simp only [F, coordIso_symm_val, WeightCoord.row_ofPos, WeightCoord.col_ofPos, pidx_div,
      pidx_mod]
    split_ifs with h <;> simp_all
  · split_ifs <;> simp_all

/-- `Ω` at the position with index `k`. -/
noncomputable def omegaI (n k : ℕ) : ℤ :=
  ∑ t ∈ range (n * n), if PV n t ∧ prk n t = k then omegaP n t else 0

/-- **`Ω` by index.** -/
theorem omegaI_eq (k : Fin (numLower n)) : omegaI n k = omegaZ n ((posIdx n).symm k) := by
  have h := sum_pidx (n := n) (fun t => if prk n t = k then omegaP n t else 0)
  rw [omegaI, show (∑ t ∈ range (n * n), if PV n t ∧ prk n t = k then omegaP n t else 0) =
    ∑ t ∈ range (n * n), if PV n t then (if prk n t = k then omegaP n t else 0) else 0 from
      sum_congr rfl fun t _ => by simp only [ite_and], ← h]
  simp only [← posIdx_val, ← omegaZ_eq]
  rw [Fintype.sum_eq_single ((posIdx n).symm k) fun e he => by
    rw [ite_eq_right_iff]; intro h'; exact absurd (by rw [← Fin.ext h']; simp) he]
  simp

/-- `Ω` at an index beyond `N` is zero. -/
theorem omegaI_of_le {k : ℕ} (hk : numLower n ≤ k) : omegaI n k = 0 := by
  have h := sum_pidx (n := n) (fun t => if prk n t = k then omegaP n t else 0)
  rw [omegaI, show (∑ t ∈ range (n * n), if PV n t ∧ prk n t = k then omegaP n t else 0) =
    ∑ t ∈ range (n * n), if PV n t then (if prk n t = k then omegaP n t else 0) else 0 from
      sum_congr rfl fun t _ => by simp only [ite_and], ← h]
  refine sum_eq_zero fun e _ => ite_eq_right_iff.2 fun h' => ?_
  exfalso
  have := (posIdx n e).isLt
  rw [posIdx_val, h'] at this
  omega

end Counting.VecVer
