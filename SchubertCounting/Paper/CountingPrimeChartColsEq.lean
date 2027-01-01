module

public import SchubertCounting.Paper.CountingPrimeChartCols
public import SchubertCounting.Paper.CountingPrimeInputDefs

/-!
# The computed column system on the input of a triple

On the input of a triple `(u, v; w)`, with `(a', z) = (w₀v, w₀w)`:
* the steps of `chartCols a' z` are the computed ones (`Counting.PrimeChart.chartSteps_get_of`);
* the supports of the current versions are the bits `csSt` (`Counting.PrimeChart.mem_colSupp_of`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset

attribute [local irreducible] nPar cP cC nOf shR shC

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n)
include hy hn

/-- On the input of a triple, the steps read from the input are the chart steps, reversed. -/
theorem chartSteps_map_of :
    (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).map (fun e => (e.1.val, e.2.1.val, e.2.2)) =
      ((List.range (nPar y 1)).map fun q => (shR y 1 q, shC y 1 q, q)).reverse :=
  invSteps_of u v w hy hn 1

/-- On the input of a triple, the number of chart steps is the number read from the input. -/
theorem length_chartSteps_of :
    (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).length = nPar y 1 := by
  simpa using congrArg List.length (chartSteps_map_of u v w hy hn)

/-- **The steps of the second chart.** -/
theorem chartSteps_get_of (g : Fin (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).length) :
    ((chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).get g).1.val = cC y g ∧
      ((chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).get g).2.1.val = cP y g ∧
      ((chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).get g).2.2 = nPar y 1 - 1 - g := by
  have hl := length_chartSteps_of u v w hy hn
  have h := List.getElem_of_eq (chartSteps_map_of u v w hy hn) (i := g.val) (by simp)
  rw [List.getElem_map, List.getElem_reverse, List.getElem_map, List.getElem_range] at h
  simp only [List.length_map, List.length_range, Prod.mk.injEq] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [cC]; exact h.1
  · rw [cP]; exact h.2.1
  · exact h.2.2

/-- On the input of a triple, the column updated at step `g` is the one read from the input. -/
theorem chartCols_p_of (g : Fin (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).length) :
    ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).p g).val = cP y g :=
  (chartSteps_get_of u v w hy hn g).2.1

/-- On the input of a triple, the column supplying the multiple at step `g` is the one read. -/
theorem chartCols_c_of (g : Fin (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).length) :
    ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).c g).val = cC y g :=
  (chartSteps_get_of u v w hy hn g).1

omit hy hn in
/-- The last step updating a column before `t`, plus one, is at most `t`. -/
theorem lastP_le (t j : ℕ) : lastP y t j ≤ t :=
  Finset.sup_le fun g hg => by
    have := Finset.mem_range.1 hg; split_ifs <;> omega

omit hy hn in
/-- One more step records it as the last update of column `j` when it updates `j`. -/
theorem lastP_succ (t j : ℕ) : lastP y (t + 1) j =
    if t < nPar y 1 then max (lastP y t j) (if cP y t = j then t + 1 else 0) else lastP y t j := by
  by_cases h : t < nPar y 1
  · rewrite [ite_eq_left h]
    unfold lastP
    have h1 : min (t + 1) (nPar y 1) = t + 1 := by omega
    have h2 : min t (nPar y 1) = t := by omega
    rewrite [h1, h2, Finset.range_add_one, Finset.sup_insert]
    exact sup_comm (α := ℕ) _ _
  · rewrite [ite_eq_right h]
    unfold lastP
    have h1 : min (t + 1) (nPar y 1) = min t (nPar y 1) := by omega
    rw [h1]

omit hy hn in
/-- One more step replaces the version of column `j` by a new one when it updates `j`. -/
theorem holdK_succ (t j : ℕ) : holdK y (t + 1) j =
    if t < nPar y 1 ∧ cP y t = j then nOf y + t else holdK y t j := by
  have hle := lastP_le (y := y) t j
  have hL := lastP_succ (y := y) t j
  unfold holdK
  by_cases h1 : t < nPar y 1
  · rewrite [ite_eq_left h1] at hL
    by_cases h2 : cP y t = j
    · rewrite [ite_eq_left h2, max_eq_right (by omega)] at hL
      rewrite [hL, ite_eq_left (show t < nPar y 1 ∧ cP y t = j from ⟨h1, h2⟩),
        ite_eq_right (show t + 1 ≠ 0 by omega)]
      omega
    · rewrite [ite_eq_right h2, max_eq_left (Nat.zero_le _)] at hL
      rewrite [hL, ite_eq_right (show ¬ (t < nPar y 1 ∧ cP y t = j) from fun h => h2 h.2)]
      rfl
  · rewrite [ite_eq_right h1] at hL
    rewrite [hL, ite_eq_right (show ¬ (t < nPar y 1 ∧ cP y t = j) from fun h => h1 h.1)]
    rfl

omit hy in
/-- Division by `n` recovers both coordinates of the index `j n + i`. -/
theorem divmod_of (j i : Fin n) : (j.val * n + i.val) / n = j.val ∧
    (j.val * n + i.val) % n = i.val := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.isLt, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- On the input of a triple, the initial supports are those of the chart columns. -/
theorem cs0_of (j i : Fin n) : cs0 y (j.val * n + i.val) =
    if i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).supp0 j then 1 else 0 := by
  obtain ⟨h1, h2⟩ := divmod_of hn j i
  have hz : ∀ x : Fin n, pinv y 2 x.val = ((Fin.revPerm * w).symm x).val := fun x =>
    pinv_of u v w hy hn 2 x.isLt
  unfold cs0
  rewrite [nOf_of u v w hy hn, h1, h2, hz i, hz j]
  simp only [chartCols, mem_filter, mem_univ, true_and, Fin.le_def]

omit hy hn in
/-- The value of one round of the supports at an entry. -/
theorem csG_apply (g : ℕ) (f : ℕ → ℕ) (e : ℕ) : csG y g f e =
    if e / nOf y = cP y g ∧ cC y g < nOf y then max (f e) (f (cC y g * nOf y + e % nOf y))
    else f e := rfl

omit hy hn in
/-- A round of the supports depends only on the entries below `n²`. -/
theorem csG_loc (g : ℕ) (f f' : ℕ → ℕ) (h : ∀ e < nOf y * nOf y, f e = f' e) {e : ℕ}
    (he : e < nOf y * nOf y) : csG y g f e = csG y g f' e := by
  have hN : 0 < nOf y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he
  unfold csG
  split_ifs with hc
  · rw [h e he, h _ (by have := Nat.mod_lt e hN; nlinarith [hc.2])]
  · exact h e he

omit hy hn in
/-- A round of the supports keeps entries below `n²` at most `1`. -/
theorem csG_le (g : ℕ) (f : ℕ → ℕ) (h : ∀ e < nOf y * nOf y, f e ≤ 1) {e : ℕ}
    (he : e < nOf y * nOf y) : csG y g f e ≤ 1 := by
  have hN : 0 < nOf y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he
  unfold csG
  split_ifs with hc
  · exact max_le (h e he) (h _ (by have := Nat.mod_lt e hN; nlinarith [hc.2]))
  · exact h e he

/-- On the input of a triple, the supports after `t` rounds are those of the chart columns. -/
theorem csLoop_of : ∀ t, t ≤ nPar y 1 → ∀ j i : Fin n,
    LinearProgramming.loopN (csG y) t (cs0 y) (j.val * n + i.val) =
      if i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t j then 1 else 0 := by
  intro t
  induction t with
  | zero => intro _ j i; exact cs0_of u v w hy hn j i
  | succ t ih =>
    intro ht j i
    have hl := length_chartSteps_of u v w hy hn
    have htG : t < (chartSteps (Fin.revPerm * v) (Fin.revPerm * w)).length := by omega
    have hp := chartCols_p_of u v w hy hn ⟨t, htG⟩
    have hc := chartCols_c_of u v w hy hn ⟨t, htG⟩
    obtain ⟨h1, h2⟩ := divmod_of hn j i
    have hcs : ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp (t + 1) j) =
        if j = (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).p ⟨t, htG⟩ then
          (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t j ∪
            (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t
              ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).c ⟨t, htG⟩)
        else (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t j := by
      simp only [ColSystem.colSupp, htG, dite_true]
    rewrite [loopN_succ, hcs, csG_apply, nOf_of u v w hy hn, h1, h2]
    by_cases hj : j = (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).p ⟨t, htG⟩
    · have hcn : cC y t < n := by
        have := ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).c ⟨t, htG⟩).isLt
        rw [hc] at this; exact this
      have hcond : j.val = cP y t ∧ cC y t < n := ⟨by rw [hj]; exact hp, hcn⟩
      rewrite [ite_eq_left hcond, ite_eq_left hj, ih (by omega) j i, ← hc,
        ih (by omega) ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).c ⟨t, htG⟩) i]
      by_cases ha : i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t j <;>
      by_cases hb : i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t
        ((chartCols (Fin.revPerm * v) (Fin.revPerm * w)).c ⟨t, htG⟩) <;> simp [ha, hb]
    · have hcond : ¬ (j.val = cP y t ∧ cC y t < n) := fun h => hj (Fin.ext (by rw [h.1, hp]))
      rewrite [ite_eq_right hcond, ite_eq_right hj]
      exact ih (by omega) j i

/-- **The supports of the current versions.** -/
theorem mem_colSupp_of {t : ℕ} (ht : t ≤ nPar y 1) (j i : Fin n) :
    i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t j ↔
      csSt y t (j.val * n + i.val) = 1 := by
  have hN := nOf_of u v w hy hn
  have hlt : j.val * n + i.val < nOf y * nOf y := by
    rw [hN]; have := j.isLt; have := i.isLt; nlinarith
  have h0 : ∀ e < nOf y * nOf y, cs0 y e ≤ 1 := fun e _ => by unfold cs0; split_ifs <;> simp
  have hinv : ∀ r, ∀ e < nOf y * nOf y, LinearProgramming.loopN (csG y) r (cs0 y) e ≤ 1 :=
    fun r => loopN_induction (csG y) (fun f => ∀ e < nOf y * nOf y, f e ≤ 1) (cs0 y) r h0
      fun g _ f hf e he => csG_le g f hf he
  have h := cv_tabLoop (B := 1) (ℓ := nOf y * nOf y) (G := csG y) (f₀ := cs0 y)
    (fun g f f' h e he => csG_loc g f f' h he) h0 t
    (fun g _ e he => csG_le g _ (hinv g) he) _ hlt
  have h' : csSt y t (j.val * n + i.val) =
      if i ∈ (chartCols (Fin.revPerm * v) (Fin.revPerm * w)).colSupp t j then 1 else 0 := by
    unfold csSt; exact h.trans (csLoop_of u v w hy hn t ht j i)
  rw [h']
  split_ifs with hm <;> simp [hm]

end Counting.PrimeChart
