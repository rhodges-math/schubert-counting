module

public import SchubertCounting.Paper.CountingPrimeChartRun

/-!
# The computed scans and products on the input of a triple

On the input of a triple `(u, v; w)`, with `a = w₀u` (`k = 0`) or `a = w₀v` (`k = 1`) and
`z = w₀w`:
* the computed scan states are those of the backwards scan of the insertion word of `a` from `z`
  (`Counting.PrimeChart.scanSt_of`);
* the computed choices are the choices of the scan (`Counting.PrimeChart.cCh_of`);
* the computed products are the products of the selected letters
  (`Counting.PrimeChart.fwdSt_of`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n) (k : Fin 3)

/-- The letters of the insertion word of permutation `k`, as numbers. -/
abbrev letL : List ℕ := (insertionWord (Fin.revPerm * ![u, v, w] k)).map Fin.val

private theorem loop_lt {G : ℕ → (ℕ → ℕ) → ℕ → ℕ} {f₀ : ℕ → ℕ} (h0 : ∀ x < n, f₀ x < n)
    (hG : ∀ r (f : ℕ → ℕ), (∀ x < n, f x < n) → ∀ x < n, G r f x < n) (K : ℕ) :
    ∀ x < n, LinearProgramming.loopN G K f₀ x < n :=
  loopN_induction G (fun f => ∀ x < n, f x < n) f₀ K h0 fun r _ f hf => hG r f hf

include hy hn

/-- On the input of a triple, the letters of an insertion word are those read from the input. -/
theorem letL_eq : letL u v w k =
    (List.range (cLen y k)).map (cWord y k) :=
  (cLetters_of u v w hy hn k).symm

/-- On the input of a triple, the length of an insertion word is the length read. -/
theorem length_letL : (letL u v w k).length = cLen y k := by
  rw [letL_eq u v w hy hn k, List.length_map, List.length_range]

/-- On the input of a triple, letter `t` of an insertion word is the letter read. -/
theorem getD_letL {t : ℕ} (ht : t < cLen y k) :
    (letL u v w k).getD t 0 = cWord y k t := by
  rw [letL_eq u v w hy hn k,
    List.getD_eq_getElem _ _ (by simpa using ht)]
  simp

/-- The letters read on the input of a triple are adjacent transpositions of `Fin n`. -/
theorem cWord_succ_lt {t : ℕ} (ht : t < cLen y k) :
    cWord y k t + 1 < n := by
  have ht' : t < (letL u v w k).length := by
    rw [length_letL u v w hy hn k]; exact ht
  rw [← getD_letL u v w hy hn k ht, List.getD_eq_getElem _ _ ht']
  simp only [List.getElem_map]
  have := ((insertionWord (Fin.revPerm * ![u, v, w] k))[t]'(by simpa using ht')).isLt
  omega

/-- The values of `w₀w` read are those of `z`. -/
theorem pval_two {x : ℕ} (hx : x < n) :
    pval y 2 x = pv (Fin.revPerm * ![u, v, w] 2) x := by
  refine (pval_of u v w hy hn 2 hx).trans ?_
  rw [pv, dite_eq_left hx]

/-- The values of `w₀ w` read on the input of a triple are below `n`. -/
theorem pval_two_lt {x : ℕ} (hx : x < n) : pval y 2 x < n := by
  exact (pval_of u v w hy hn 2 hx).trans_lt (Fin.isLt _)

/-- A round of the scan keeps values below `n`. -/
theorem scanG_lt (r : ℕ) (f : ℕ → ℕ) (hf : ∀ x < n, f x < n) {x : ℕ} (hx : x < n) :
    scanG y k r f x < n := by
  unfold scanG; rw [nOf_of u v w hy hn]; exact gswap_lt hf hx

/-- A round of the scan depends only on the values below `n`. -/
theorem scanG_loc (r : ℕ) (f f' : ℕ → ℕ) (hf : ∀ x < n, f x = f' x) {x : ℕ} (hx : x < n) :
    scanG y k r f x = scanG y k r f' x := by
  unfold scanG; rw [nOf_of u v w hy hn]
  exact gswap_congr hf (fun hi => by rw [hf _ hi, hf _ (by omega)]) hx

/-- The scan loop on functions computes the backwards scan. -/
theorem scanLoop_eq : ∀ K, K ≤ cLen y k → ∀ x < n,
    LinearProgramming.loopN (scanG y k) K (pval y 2) x =
      (scanN ((letL u v w k).drop (cLen y k - K))
        (pv (Fin.revPerm * ![u, v, w] 2))).1 x := by
  intro K
  induction K with
  | zero =>
    intro _ x hx
    rw [loopN_zero, Nat.sub_zero, ← length_letL u v w hy hn k,
      List.drop_length, pval_two u v w hy hn hx]
    rfl
  | succ K ihK =>
    intro hK x hx
    set T := cLen y k
    have hm : T - (K + 1) < (letL u v w k).length := by
      rw [length_letL u v w hy hn k]; omega
    have ih := ihK (by omega)
    rw [loopN_succ, scanN_drop _ _ hm, show T - (K + 1) + 1 = T - K by omega,
      getD_letL u v w hy hn k (by omega)]
    have hi := cWord_succ_lt u v w hy hn k (t := T - (K + 1)) (by omega)
    have key : ∀ st : (ℕ → ℕ) × List Bool, (scanStepN (cWord y k (T - (K + 1))) st).1 x =
        gswap n (cWord y k (T - (K + 1)))
          (st.1 (cWord y k (T - (K + 1)) + 1) < st.1 (cWord y k (T - (K + 1)))) st.1 x :=
      fun st => by unfold scanStepN gswap; simp only [hi, true_and]; split_ifs <;> rfl
    have hG : scanG y k K (LinearProgramming.loopN (scanG y k) K (pval y 2)) x =
        gswap n (cWord y k (T - (K + 1))) (LinearProgramming.loopN (scanG y k) K (pval y 2)
          (cWord y k (T - (K + 1)) + 1) < LinearProgramming.loopN (scanG y k) K (pval y 2)
          (cWord y k (T - (K + 1)))) (LinearProgramming.loopN (scanG y k) K (pval y 2)) x := by
      rw [scanG, nOf_of u v w hy hn, show T - 1 - K = T - (K + 1) by omega]
    rw [hG, key]
    exact gswap_congr ih (fun _ => by rw [ih _ hi, ih _ (by omega)]) hx

/-- **The computed scan states.** -/
theorem scanSt_of {K : ℕ} (hK : K ≤ cLen y k) {x : ℕ} (hx : x < n) :
    scanSt y k K x =
      (scanN ((letL u v w k).drop (cLen y k - K))
        (pv (Fin.revPerm * ![u, v, w] 2))).1 x := by
  have hN := nOf_of u v w hy hn
  have h := cv_tabLoop (B := nOf y) (ℓ := nOf y) (G := scanG y k) (f₀ := pval y 2)
    (fun r f f' h x hx => scanG_loc u v w hy hn k r f f' (fun x hx => h x (by omega))
      (by omega)) (fun x hx => by rw [hN]; exact (pval_two_lt u v w hy hn (by omega)).le) K
    (fun r _ x hx => by
      rw [hN]
      exact (scanG_lt u v w hy hn k r _ (loop_lt (fun x hx => pval_two_lt u v w hy hn hx)
        (scanG_lt u v w hy hn k) r) (by omega)).le) x (by omega)
  exact h.trans (scanLoop_eq u v w hy hn k K hK x hx)

/-- **The computed choices** are the choices of the scan. -/
theorem cCh_of {t : ℕ} (ht : t < cLen y k) :
    cCh y k t =
      (scanChoices (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * ![u, v, w] 2)).getD t false := by
  have hs : scanChoices (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * ![u, v, w] 2) =
      (scanN (letL u v w k) (pv (Fin.revPerm * ![u, v, w] 2))).2 := by
    rw [scanN_map]; rfl
  have hi := cWord_succ_lt u v w hy hn k ht
  rw [hs, scanN_choice _ _ t (by rw [length_letL u v w hy hn k]; exact ht),
    getD_letL u v w hy hn k ht, cCh, scanSt_of u v w hy hn k (by omega) hi,
    scanSt_of u v w hy hn k (by omega) (by omega), show cLen y k -
      (cLen y k - 1 - t) = t + 1 by omega]

/-- A round of the product of the selected letters keeps values below `n`. -/
theorem fwdG_lt (r : ℕ) (f : ℕ → ℕ) (hf : ∀ x < n, f x < n) {x : ℕ} (hx : x < n) :
    fwdG y k r f x < n := by
  unfold fwdG; rw [nOf_of u v w hy hn]; exact gswap_lt hf hx

/-- A round of the product of the selected letters depends only on the values below `n`. -/
theorem fwdG_loc (r : ℕ) (f f' : ℕ → ℕ) (hf : ∀ x < n, f x = f' x) {x : ℕ} (hx : x < n) :
    fwdG y k r f x = fwdG y k r f' x := by
  unfold fwdG; rw [nOf_of u v w hy hn]
  exact gswap_congr hf (fun _ => Iff.rfl) hx

/-- The choices of the scan of permutation `k`. -/
abbrev chL : List Bool := scanChoices (Fin.revPerm * ![u, v, w] k) (Fin.revPerm * ![u, v, w] 2)

/-- The product loop on functions computes the products of the selected letters. -/
theorem fwdLoop_eq : ∀ t, t ≤ cLen y k → ∀ x < n,
    LinearProgramming.loopN (fwdG y k) t (fun x => x) x =
      fwdN (pv (1 : Equiv.Perm (Fin n))) (letL u v w k) (chL u v w k) t x := by
  intro t
  induction t with
  | zero => intro _ x hx; simp [fwdN, pv, hx]
  | succ t iht =>
    intro ht x hx
    have hl := length_letL u v w hy hn k
    have hc : (chL u v w k).length = cLen y k := by
      rw [length_scanChoices, ← hl, List.length_map]
    have hi := cWord_succ_lt u v w hy hn k (t := t) (by omega)
    have ih := iht (by omega)
    rw [loopN_succ, fwdN_succ _ _ _ t (by omega) (by omega), getD_letL u v w hy hn k (by omega),
      ← cCh_of u v w hy hn k (by omega)]
    have hG : fwdG y k t (LinearProgramming.loopN (fwdG y k) t fun x => x) x =
        gswap n (cWord y k t) (cCh y k t = true)
          (LinearProgramming.loopN (fwdG y k) t fun x => x) x := by
      rw [fwdG, nOf_of u v w hy hn]
    have key : ∀ g : ℕ → ℕ, (if cCh y k t = true then swapF (cWord y k t) g else g) x =
        gswap n (cWord y k t) (cCh y k t = true) g x :=
      fun g => by unfold gswap; simp only [hi, true_and]; split_ifs <;> rfl
    rw [hG, key]
    exact gswap_congr ih (fun _ => Iff.rfl) hx

/-- **The computed products of the selected letters.** -/
theorem fwdSt_of {t : ℕ} (ht : t ≤ cLen y k) {x : ℕ} (hx : x < n) :
    fwdSt y k t x =
      fwdN (pv (1 : Equiv.Perm (Fin n))) (letL u v w k) (chL u v w k) t x := by
  have hN := nOf_of u v w hy hn
  have h := cv_tabLoop (B := nOf y) (ℓ := nOf y) (G := fwdG y k) (f₀ := fun x => x)
    (fun r f f' h x hx => fwdG_loc u v w hy hn k r f f' (fun x hx => h x (by omega))
      (by omega)) (fun x hx => hx.le) t
    (fun r _ x hx => by
      rw [hN]
      exact (fwdG_lt u v w hy hn k r _ (loop_lt (n := n) (fun x hx => hx)
        (fwdG_lt u v w hy hn k) r) (by omega)).le) x (by omega)
  exact h.trans (fwdLoop_eq u v w hy hn k t ht x hx)

end Counting.PrimeChart
