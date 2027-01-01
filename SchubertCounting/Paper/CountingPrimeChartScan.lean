module

public import SchubertCounting.Paper.CountingPrimeChartWord

/-!
# The backwards scan and the recorded shears as lists of numbers

A permutation `σ` of `Fin n` is read as the function `x ↦ σ(x)` on numbers
(`Counting.PrimeChart.pv`, zero from `n` on); multiplying by `s_i` on the right exchanges the
values at `i` and `i + 1` (`Counting.PrimeChart.pv_mul_adjSwap`). In these terms:
* the backwards scan of §2.4 (`Counting.PrimeChart.scanN_map`): the choice at the letter `t` is
  decided by the scan state of the letters after `t` (`Counting.PrimeChart.scanN_choice`), and
  each state is one step from the next (`Counting.PrimeChart.scanN_drop`);
* the product of the selected letters before `t` (`Counting.PrimeChart.fwdN`), one step at a time
  (`Counting.PrimeChart.fwdN_succ`);
* the shears of the chart (`Counting.PrimeChart.shearSteps_eq`) and the recorded inverse shears
  (`Counting.PrimeChart.invSteps_reverse`), one for each omitted letter;
* the omitted letters in order (`Counting.PrimeChart.flatMap_range_opt`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Finset

variable {n : ℕ}

/-- `f` after exchanging the arguments `i` and `i + 1`. -/
def swapF (i : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  f (if x = i then i + 1 else if x = i + 1 then i else x)

/-- The values of a permutation on numbers, zero from `n` on. -/
def pv (σ : Equiv.Perm (Fin n)) (x : ℕ) : ℕ := if h : x < n then (σ ⟨x, h⟩).val else 0

/-- The values of a permutation on numbers agree with its values on `Fin n`. -/
theorem pv_fin (σ : Equiv.Perm (Fin n)) (x : Fin n) : pv σ x.val = (σ x).val := by
  simp [pv]

/-- Multiplying by an adjacent transposition exchanges two arguments of the values. -/
theorem pv_mul_adjSwap (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    pv (σ * adjSwap i) = swapF i.val (pv σ) := by
  funext x
  have hi : i.val + 1 < n := by omega
  simp only [pv, swapF, Equiv.Perm.mul_apply, adjSwap, Equiv.swap_apply_def, letterLeft,
    letterRight, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

/-! ### The backwards scan -/

/-- One step of the scan on numbers. -/
def scanStepN (i : ℕ) (st : (ℕ → ℕ) × List Bool) : (ℕ → ℕ) × List Bool :=
  if st.1 (i + 1) < st.1 i then (swapF i st.1, true :: st.2) else (st.1, false :: st.2)

/-- The backwards scan on numbers. -/
def scanN (w : List ℕ) (f : ℕ → ℕ) : (ℕ → ℕ) × List Bool := w.foldr scanStepN (f, [])

/-- **The scan on numbers is the backwards scan.** -/
theorem scanN_map (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n)) :
    scanN (word.map Fin.val) (pv z) = (pv (backwardScan word z).1, (backwardScan word z).2) := by
  induction word with
  | nil => rfl
  | cons i w ih =>
    have hi : i.val + 1 < n := by omega
    change scanStepN i.val (scanN (w.map Fin.val) (pv z)) = _
    rw [ih, backwardScan_cons, scanStep, scanStepN]
    have hc : pv (backwardScan w z).1 (i.val + 1) < pv (backwardScan w z).1 i.val ↔
        (backwardScan w z).1 (letterRight i) < (backwardScan w z).1 (letterLeft i) := by
      rw [Fin.lt_def, ← pv_fin, ← pv_fin]; rfl
    by_cases h : (backwardScan w z).1 (letterRight i) < (backwardScan w z).1 (letterLeft i)
    · rw [ite_eq_left (hc.2 h), ite_eq_left h, pv_mul_adjSwap]
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h]

/-- **A choice of the scan** is decided by the state of the letters after it. -/
theorem scanN_choice (L : List ℕ) (f : ℕ → ℕ) : ∀ t, t < L.length →
    (scanN L f).2.getD t false = decide ((scanN (L.drop (t + 1)) f).1 (L.getD t 0 + 1) <
      (scanN (L.drop (t + 1)) f).1 (L.getD t 0)) := by
  induction L with
  | nil => intro t ht; simp at ht
  | cons i L ih =>
    intro t ht
    change (scanStepN i (scanN L f)).2.getD t false = _
    cases t with
    | zero => unfold scanStepN; split_ifs with h <;> simp [h]
    | succ t =>
      have h2 : (scanStepN i (scanN L f)).2.getD (t + 1) false = (scanN L f).2.getD t false := by
        unfold scanStepN; split_ifs <;> rfl
      rw [h2, ih t (by simp at ht; omega)]
      rfl

/-- **One scan step.** -/
theorem scanN_drop (L : List ℕ) (f : ℕ → ℕ) {m : ℕ} (hm : m < L.length) :
    (scanN (L.drop m) f).1 = (scanStepN (L.getD m 0) (scanN (L.drop (m + 1)) f)).1 := by
  rw [List.drop_eq_getElem_cons hm, List.getD_eq_getElem _ _ hm]
  rfl

/-! ### The product of the selected letters -/

/-- The product of the selected letters before `t`, on numbers, from `f`. -/
def fwdN : (ℕ → ℕ) → List ℕ → List Bool → ℕ → ℕ → ℕ
  | f, _, _, 0 => f
  | f, [], _, _ + 1 => f
  | f, _ :: _, [], _ + 1 => f
  | f, i :: w, c :: ch, t + 1 => fwdN (if c then swapF i f else f) w ch t

/-- **One step of the product.** -/
theorem fwdN_succ : ∀ (f : ℕ → ℕ) (L : List ℕ) (ch : List Bool) (t : ℕ), t < L.length →
    t < ch.length → fwdN f L ch (t + 1) =
      if ch.getD t false then swapF (L.getD t 0) (fwdN f L ch t) else fwdN f L ch t
  | _, [], _, _, h, _ => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h
  | f, i :: w, c :: ch, 0, _, _ => by
    cases c <;> simp [fwdN]
  | f, i :: w, c :: ch, t + 1, h1, h2 => by
    rw [fwdN, fwdN_succ _ w ch t (by simp at h1; omega) (by simp at h2; omega)]
    rfl

/-- Counting the omitted letters in a prefix of a list of choices with a new first choice. -/
theorem take_succ_count (c : Bool) (ch : List Bool) (t : ℕ) :
    ((c :: ch).take (t + 1)).count false = (ch.take t).count false + if c then 0 else 1 := by
  cases c <;> simp

/-- **The shears of the chart**, one for each omitted letter. -/
theorem shearSteps_eq (r : ℕ) : ∀ (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (ch : List Bool) (t₀ : ℕ), ch.length = word.length →
    shearSteps r σ word ch t₀ = (List.range word.length).flatMap fun t =>
      if ch.getD t false then [] else
        [(fwdN (pv σ) (word.map Fin.val) ch t ((word.map Fin.val).getD t 0 + 1),
          fwdN (pv σ) (word.map Fin.val) ch t ((word.map Fin.val).getD t 0),
          parLab r (t₀ + (ch.take t).count false))]
  | _, [], _, _, _ => by simp [shearSteps]
  | _, _ :: _, [], _, h => by simp at h
  | σ, i :: w, c :: ch, t₀, h => by
    have hi : i.val + 1 < n := by omega
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases c
    · rw [shearSteps, shearSteps_eq r σ w ch (t₀ + 1) h]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, fwdN, List.take_zero, List.count_nil, add_zero, List.singleton_append,
        List.cons.injEq]
      refine ⟨?_, List.flatMap_congr fun t _ => ?_⟩
      · rw [← pv_fin σ (letterRight i), ← pv_fin σ (letterLeft i)]; rfl
      · rw [take_succ_count]; simp [add_assoc, add_comm 1]
    · rw [shearSteps, shearSteps_eq r (σ * adjSwap i) w ch t₀ h, pv_mul_adjSwap]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, List.map_cons, fwdN,
        List.nil_append]
      refine List.flatMap_congr fun t _ => ?_
      rw [take_succ_count]; simp

/-- **The recorded inverse shears**, in reverse product order: one for each omitted letter. -/
theorem invSteps_reverse : ∀ (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (ch : List Bool), ch.length = word.length →
    (invSteps σ word ch).reverse.map (fun e => (e.1.val, e.2.1.val, e.2.2)) =
      (List.range word.length).flatMap fun t =>
        if ch.getD t false then [] else
          [(fwdN (pv σ) (word.map Fin.val) ch t ((word.map Fin.val).getD t 0 + 1),
            fwdN (pv σ) (word.map Fin.val) ch t ((word.map Fin.val).getD t 0),
            (ch.take t).count false)]
  | _, [], _, _ => by simp [invSteps]
  | _, _ :: _, [], h => by simp at h
  | σ, i :: w, c :: ch, h => by
    have hi : i.val + 1 < n := by omega
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases c
    · rw [invSteps, List.reverse_append, ← List.map_reverse, List.map_append, List.map_map]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true,
        ↓reduceIte, fwdN, List.take_zero, List.count_nil, List.singleton_append,
        List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [← pv_fin σ (letterRight i), ← pv_fin σ (letterLeft i)]; rfl
      · have ih := invSteps_reverse σ w ch h
        have := congrArg (List.map fun e : ℕ × ℕ × ℕ => (e.1, e.2.1, e.2.2 + 1)) ih
        rw [List.map_map] at this
        refine this.trans ?_
        rw [List.map_flatMap]
        refine List.flatMap_congr fun t _ => ?_
        rw [take_succ_count]
        split_ifs <;> simp_all
    · rw [invSteps, invSteps_reverse (σ * adjSwap i) w ch h, pv_mul_adjSwap]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, List.map_cons, fwdN,
        List.nil_append]
      refine List.flatMap_congr fun t _ => ?_
      rw [take_succ_count]; simp

/-- **The omitted letters in order**: a list with one entry for each `t` with `c t` false is
indexed by the number of such `t` before it. -/
theorem flatMap_range_opt {α : Type*} (c : ℕ → Bool) (E : ℕ → α) (T : ℕ) :
    (List.range T).flatMap (fun t => if c t then [] else [E t]) =
      (List.range (bstart (fun t => if c t then 0 else 1) T)).map
        fun k => E (bidx (fun t => if c t then 0 else 1) T k) := by
  have h := flatMap_range_map (fun t => if c t then 0 else 1) (fun t _ => E t) T
  refine Eq.trans ?_ h
  refine List.flatMap_congr fun t _ => ?_
  split_ifs <;> rfl

end Counting.PrimeChart
