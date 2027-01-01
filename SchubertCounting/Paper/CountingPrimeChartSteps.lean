module

public import SchubertCounting.Paper.CountingPrimeChartRunEq

/-!
# The shears of the two charts, computed

The omitted letters of the scan of permutation `k` are numbered in order
(`Counting.PrimeChart.nPar` of them; the letter of number `q` is `Counting.PrimeChart.posF`).
The shear of number `q` exchanges the rows `shR` and `shC` (the product of the selected letters
before it at `i + 1` and `i`). On the input of a triple:
* the shears of the first chart are these, in order;
* the recorded steps of the second chart in the square system are these in reverse order
  (`Counting.PrimeChart.chartSteps_get_of`).
All are polynomial-time numbers.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset

/-- `1` at an omitted letter, `0` at a selected one. -/
noncomputable def omit1 (y : List Bool) (k t : ℕ) : ℕ := if cCh y k t then 0 else 1

/-- The number of omitted letters. -/
noncomputable def nPar (y : List Bool) (k : ℕ) : ℕ := bstart (omit1 y k) (cLen y k)

/-- The letter of the omitted letter of number `q`. -/
noncomputable def posF (y : List Bool) (k q : ℕ) : ℕ := bidx (omit1 y k) (cLen y k) q

/-- The first row of the shear of number `q`. -/
noncomputable def shR (y : List Bool) (k q : ℕ) : ℕ :=
  fwdSt y k (posF y k q) (cWord y k (posF y k q) + 1)

/-- The second row of the shear of number `q`. -/
noncomputable def shC (y : List Bool) (k q : ℕ) : ℕ :=
  fwdSt y k (posF y k q) (cWord y k (posF y k q))

/-! ### Polynomial time -/

variable {X : List Bool → List Bool} {I : List Bool → ℕ}

/-- The indicators of the omitted letters form a polynomial-time family. -/
theorem omit1_ufam {k : ℕ} : UFam fun y t => omit1 y k t :=
  UFam.of fun hX hI => UnaryFn.ite (cCh_fpPred hX hI) (UnaryFn.const 0) (UnaryFn.const 1)

/-- The number of omitted letters is a polynomial-time number. -/
theorem nPar_unary {k : ℕ} (hX : X ∈ FP) : UnaryFn fun z => nPar (X z) k :=
  omit1_ufam.bstart.at hX (cLen_unary hX)

/-- The positions of the omitted letters form a polynomial-time family. -/
theorem posF_ufam {k : ℕ} : UFam fun y q => posF y k q :=
  omit1_ufam.bidx (cLen_unary (X := fun z => z) id_mem_FP)

/-- The first rows of the shears form a polynomial-time family. -/
theorem shR_ufam {k : ℕ} : UFam fun y q => shR y k q :=
  UFam.of fun hX hI => fwdSt_unary hX (posF_ufam.at hX hI)
    ((cWord_ufam.at hX (posF_ufam.at hX hI)).add (UnaryFn.const 1))

/-- The second rows of the shears form a polynomial-time family. -/
theorem shC_ufam {k : ℕ} : UFam fun y q => shC y k q :=
  UFam.of fun hX hI => fwdSt_unary hX (posF_ufam.at hX hI) (cWord_ufam.at hX (posF_ufam.at hX hI))

/-! ### Blocks of size at most one -/

/-- An entry before the end of the first `m` blocks lies in the block given by `bidx`. -/
theorem bidx_spec (c : ℕ → ℕ) : ∀ m t, t < bstart c m →
    bstart c (bidx c m t) ≤ t ∧ t < bstart c (bidx c m t) + c (bidx c m t)
  | 0, t, h => by simp [bstart] at h
  | m + 1, t, h => by
    by_cases ht : t < bstart c m
    · rw [bidx_of_lt c ht]; exact bidx_spec c m t ht
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ht)
      rw [bstart_succ] at h
      rw [bidx_block c (by omega)]
      omega

/-- For blocks of size at most one, the block of an entry starts at that entry. -/
theorem bstart_bidx_of_le_one {c : ℕ → ℕ} (hc : ∀ t, c t ≤ 1) {m t : ℕ} (h : t < bstart c m) :
    bstart c (bidx c m t) = t := by
  have := bidx_spec c m t h; have := hc (bidx c m t); omega

/-- The number of omitted letters in a prefix is a sum of indicators. -/
theorem count_take_eq (ch : List Bool) : ∀ t, t ≤ ch.length →
    (ch.take t).count false = bstart (fun t => if ch.getD t false then 0 else 1) t
  | 0, _ => by simp [bstart]
  | t + 1, h => by
    rw [List.take_add_one, List.count_append, count_take_eq ch t (by omega), bstart_succ,
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    cases ch[t] <;> simp

/-! ### On the input of a triple -/

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n) (k : Fin 3)
include hy hn

/-- On the input of a triple, the list of choices has the length of the insertion word. -/
theorem length_chL : (chL u v w k).length = cLen y k := by
  rw [length_scanChoices, ← List.length_map (f := Fin.val), length_letL u v w hy hn k]

/-- The shears, with their letters, as a list over the letters. -/
theorem shear_flatMap {α : Type*} (F : ℕ → ℕ → ℕ → α) :
    ((List.range (letL u v w k).length).flatMap fun t =>
      if (chL u v w k).getD t false then [] else
        [F (fwdN (pv (1 : Equiv.Perm (Fin n))) (letL u v w k) (chL u v w k) t
            ((letL u v w k).getD t 0 + 1))
          (fwdN (pv (1 : Equiv.Perm (Fin n))) (letL u v w k) (chL u v w k) t
            ((letL u v w k).getD t 0)) (((chL u v w k).take t).count false)]) =
      (List.range (nPar y k)).map fun q => F (shR y k q) (shC y k q) q := by
  have hT := length_letL u v w hy hn k
  have hc := length_chL u v w hy hn k
  rw [hT]
  have h1 : ∀ t ∈ List.range (cLen y k), (if (chL u v w k).getD t false then [] else
      [F (fwdN (pv (1 : Equiv.Perm (Fin n))) (letL u v w k) (chL u v w k) t
          ((letL u v w k).getD t 0 + 1))
        (fwdN (pv (1 : Equiv.Perm (Fin n))) (letL u v w k) (chL u v w k) t
          ((letL u v w k).getD t 0)) (((chL u v w k).take t).count false)]) =
      if cCh y k t then [] else
        [F (fwdSt y k t (cWord y k t + 1)) (fwdSt y k t (cWord y k t))
          (bstart (omit1 y k) t)] := fun t ht => by
    have ht' := List.mem_range.1 ht
    have hi := cWord_succ_lt u v w hy hn k ht'
    have hb : bstart (fun t => if (chL u v w k).getD t false then 0 else 1) t =
        bstart (omit1 y k) t := Finset.sum_congr rfl fun t' ht'' => by
      rw [omit1, cCh_of u v w hy hn k (by simp at ht''; omega)]
    rw [← cCh_of u v w hy hn k ht', getD_letL u v w hy hn k ht',
      fwdSt_of u v w hy hn k ht'.le hi, fwdSt_of u v w hy hn k ht'.le (by omega),
      count_take_eq _ t (by omega), hb]
  have ho : (fun t => if cCh y k t = true then 0 else 1) = omit1 y k := rfl
  rw [List.flatMap_congr h1, flatMap_range_opt, ho]
  refine List.map_congr_left fun q hq => ?_
  rw [bstart_bidx_of_le_one (c := omit1 y k) (fun t => by unfold omit1; split_ifs <;> simp)
    (List.mem_range.1 hq)]
  rfl

/-- **The recorded steps of the chart**, in reverse order. -/
theorem invSteps_of :
    (invSteps 1 (insertionWord (Fin.revPerm * ![u, v, w] k)) (chL u v w k)).map
      (fun e => (e.1.val, e.2.1.val, e.2.2)) =
      ((List.range (nPar y k)).map fun q => (shR y k q, shC y k q, q)).reverse := by
  rw [← shear_flatMap u v w hy hn k fun a b q => (a, b, q), List.length_map,
    ← invSteps_reverse 1 _ _ (by rw [length_chL u v w hy hn k, ← length_letL u v w hy hn k,
      List.length_map]), List.map_reverse, List.reverse_reverse]

end Counting.PrimeChart
