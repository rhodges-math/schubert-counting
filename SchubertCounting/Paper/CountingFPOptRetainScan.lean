module

public import SchubertCounting.Paper.CountingCompletionScan
public import SchubertCounting.Paper.CountingFPImpRows

/-!
# Bounded scans of word lists for the completion

Scan the candidates in order, appending exactly those that pass the test against
the current encoded list. The list uses a fixed number of slots throughout the loop.
-/

@[expose] public section

namespace Counting.OptFP

open SkewFields CanonFP FPLinearAlgebra LinearProgramming Complexity SkewFP FPNormRank

/-- Scan a fixed indexed list from the empty encoded word list. -/
def retainScanS (g D n : ℕ) (candidate : ℕ → List Bool)
    (test : List Bool → List Bool → Bool) : List Bool :=
  loopN (fun i acc => if test acc (candidate i) then appendWordS g D acc (candidate i) else acc)
    n (emptyRowsS g D)

/-- The scan maintains a word list code at the fixed capacity. -/
theorem length_retainScanS (g D n : ℕ) (candidate : ℕ → List Bool)
    (test : List Bool → List Bool → Bool) :
    (retainScanS g D n candidate test).length = D + 1 + D * (D * (2 * g + 1)) := by
  unfold retainScanS
  apply length_loopN
  · intro i s hs
    split_ifs
    · exact length_appendWordS _ _ _ _
    · exact hs
  · rw [emptyRowsS_eq]
    exact length_listCode (L := []) (Nat.zero_le _)

private theorem retainScan_append' {A : Type*} (test : List (List A) → List A → Bool)
    (xs ys : List (List A)) (acc : List (List A)) :
    retainScan test acc (xs ++ ys) = retainScan test (retainScan test acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, retainScan, ih, retainScan]

private theorem retainScan_tail {A : Type*} (test : List (List A) → List A → Bool)
    (xs acc : List (List A)) :
    ∃ suf, retainScan test acc xs = acc ++ suf ∧ suf.Sublist xs := by
  induction xs generalizing acc with
  | nil => exact ⟨[], by simp [retainScan]⟩
  | cons x xs ih =>
    rw [retainScan]
    split_ifs
    · obtain ⟨suf, hs, hsub⟩ := ih (acc ++ [x])
      exact ⟨x :: suf, by simpa only [List.append_assoc, List.singleton_append] using hs,
        hsub.cons_cons x⟩
    · obtain ⟨suf, hs, hsub⟩ := ih acc
      exact ⟨suf, hs, hsub.cons x⟩

/-- The bounded scan is polynomial-time if its candidate and test functions are. -/
theorem retainScanS_FP {G D N : List Bool → ℕ}
    {candidate : List Bool → ℕ → List Bool}
    {test : List Bool → List Bool → List Bool → Bool}
    (hG : UnaryFn G) (hD : UnaryFn D) (hN : UnaryFn N)
    (hC : (fun q => candidate (pairFst q) (pairSnd q).length) ∈ FP)
    (hT : ∀ {Z A V : List Bool → List Bool}, Z ∈ FP → A ∈ FP → V ∈ FP →
      FPPred fun q => test (Z q) (A q) (V q) = true) :
    (fun q => retainScanS (G q) (D q) (N q) (candidate q) (test q)) ∈ FP := by
  have hA : (fun q : List Bool => pairSnd (pairFst q)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hC' : (fun q => candidate (pairFst (pairFst q)) (pairSnd q).length) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp (Cobham.pairFn_mem_FP ctx₂_mem_FP pairSnd_mem_FP) hC)
      fun q => by simp
  refine loopN_mem_FP (step := fun q i acc => if test q acc (candidate q i) then
      appendWordS (G q) (D q) acc (candidate q i) else acc)
    (FPPred.ite_mem_FP (hT ctx₂_mem_FP hA hC')
      (appendWordS_FP hG.lift.lift hD.lift.lift hA hC') hA)
    (emptyRowsS_FP hG hD) hN
    ((hD.add (UnaryFn.const 1)).add
      (hD.mul (hD.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)))))
    ?_ ?_
  · intro q i s hs
    split_ifs
    · exact length_appendWordS _ _ _ _
    · exact hs
  · intro q
    rw [emptyRowsS_eq]
    exact length_listCode (L := []) (Nat.zero_le _)

end Counting.OptFP
