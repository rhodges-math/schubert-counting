module

public import SchubertCounting.Paper.CountingBlockFactorProducts
public import SchubertCounting.Paper.CountingBlockLowScan

/-! # Separating the high-block chart factors from the shuffle -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

/-- The permutation of the crossing factors alone, through the first `r`
high insertions. -/
def highBlockShuffle (m n : ℕ) : (r : ℕ) → r ≤ m → Equiv.Perm (Fin (m + n))
  | 0, _ => 1
  | r + 1, hr =>
    let j : Fin m := ⟨r, hr⟩
    highBlockShuffle m n r (Nat.le_of_succ_le hr) *
      wordPerm (descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val))

private theorem right_lt_of_mem_insertionWordUpTo {m : ℕ} (a : Equiv.Perm (Fin m))
    (r : ℕ) (hr : r ≤ m) {i : Fin (m - 1)}
    (hi : i ∈ insertionWordUpTo a r) : (letterRight i).val < r := by
  induction r with
  | zero => simp [insertionWordUpTo] at hi
  | succ r ih =>
    rw [insertionWordUpTo_succ a r hr] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (ih (Nat.le_of_succ_le hr) hi).trans (Nat.lt_succ_self r)
    · unfold insertionBlock descBlock at hi
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      have hk := k.isLt
      change k.val < r - insertPos a ⟨r, hr⟩ at hk
      change r - 1 - k.val + 1 < r + 1
      omega

variable {Q : Type*} [Ring Q]

/-- In the high insertion suffix, the cross-block factors can be moved before the
component factors. The crossings consume no parameters, and the component factor reads
the same parameters as in the original chart. -/
theorem factorProd_highInsertionWord {m n : ℕ}
    (u : Equiv.Perm (Fin m)) (U : Equiv.Perm (Fin n)) (r : ℕ) (hr : r ≤ m)
    (a : Equiv.Perm (Fin (m + n))) (zH : Equiv.Perm (Fin m)) (zL : Equiv.Perm (Fin n))
    (hHigh : ∀ j : Fin m, j.val < r → a (Fin.castAdd n j) = Fin.addNat (zH j) n)
    (hLow : ∀ i : Fin n, a (lowPanelPosition r hr i) = Fin.castLE (Nat.le_add_left n m) (zL i))
    (q : ℕ → Q) :
    let H := highInsertionWord u U r hr
    let w := insertionWordUpTo (Fin.revPerm * u) r
    let C := (backwardScan H a).2
    let D := (backwardScan w zH).2
    C.count false = D.count false ∧
      factorProd H C q = permBlock (highBlockShuffle m n r hr) *
        factorProd (w.map (castBlockLetter (n := n))) D q := by
  induction r generalizing a zH q with
  | zero =>
    simp [highInsertionWord, insertionWordUpTo, backwardScan, factorProd, highBlockShuffle,
      permBlock_one]
  | succ r ih =>
    let j : Fin m := ⟨r, hr⟩
    let nativeWord := insertionBlock (Fin.revPerm * u) j
    let embeddedWord := nativeWord.map (castBlockLetter (n := n))
    let native := backwardScan embeddedWord a
    let nativeSmall := backwardScan nativeWord zH
    let crossWord := descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val)
    let cross := backwardScan crossWord native.1
    let H₀ := highInsertionWord u U r (Nat.le_of_succ_le hr)
    let w₀ := insertionWordUpTo (Fin.revPerm * u) r
    let C₀ := (backwardScan H₀ cross.1).2
    let D₀ := (backwardScan w₀ nativeSmall.1).2
    obtain ⟨hChoice, hSelected, hHigh', hLow'⟩ :=
      scanHighBlock_step u r hr a zH zL hHigh hLow
    obtain ⟨hCount, hFactor⟩ := ih (Nat.le_of_succ_le hr) cross.1 nativeSmall.1 hHigh' hLow' q
    have hH : highInsertionWord u U (r + 1) hr = H₀ ++ crossWord ++ embeddedWord :=
      highInsertionWord_succ u U r hr
    have hW : insertionWordUpTo (Fin.revPerm * u) (r + 1) = w₀ ++ nativeWord :=
      insertionWordUpTo_succ (Fin.revPerm * u) r hr
    have hCrossLen : crossWord.length = n := by simp [crossWord, descBlock]
    let R := List.replicate crossWord.length true
    have hR : cross.2 = R :=
      hSelected.trans (congrArg (fun i => List.replicate i true) hCrossLen.symm)
    have hC : (backwardScan (highInsertionWord u U (r + 1) hr) a).2 = C₀ ++ R ++ native.2 := by
      rw [hH, backwardScan_append_parts, backwardScan_append_parts]
      change (C₀ ++ cross.2) ++ native.2 = _
      rw [hR]
    have hD : (backwardScan (insertionWordUpTo (Fin.revPerm * u) (r + 1)) zH).2 =
        D₀ ++ nativeSmall.2 := by
      rw [hW, backwardScan_append_parts]
    have hLenC : C₀.length = H₀.length := length_backwardScan _ _
    have hLen : (C₀ ++ R).length = (H₀ ++ crossWord).length := by simp [hLenC, R]
    have hLenD : D₀.length = (w₀.map (castBlockLetter (n := n))).length := by
      simp only [List.length_map, D₀, length_backwardScan]
    have hNativeCount : C₀.count false = D₀.count false := hCount
    have hCount' : (C₀ ++ R).count false = D₀.count false := by
      rw [List.count_append, hNativeCount]
      simp [R, List.count_replicate]
    have hComm : permBlock (wordPerm crossWord) *
        factorProd (w₀.map (castBlockLetter (n := n))) D₀ q =
        factorProd (w₀.map (castBlockLetter (n := n))) D₀ q *
          (permBlock (wordPerm crossWord) : Matrix (Fin (m + n)) (Fin (m + n)) Q) := by
      apply permBlock_mul_factorProd_comm
      intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      have hR := right_lt_of_mem_insertionWordUpTo (Fin.revPerm * u) r
        (Nat.le_of_succ_le hr) hk
      have hCross (s) (hs : s ∈ crossWord) : r ≤ s.val := by
        unfold crossWord descBlock at hs
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
        have hi := i.isLt
        change r ≤ r + n - 1 - i.val
        omega
      exact ⟨wordPerm_preserves_prefix r crossWord hCross _ ((Nat.lt_succ_self _).trans hR),
        wordPerm_preserves_prefix r crossWord hCross _ hR⟩
    change (backwardScan (highInsertionWord u U (r + 1) hr) a).2.count false =
        (backwardScan (insertionWordUpTo (Fin.revPerm * u) (r + 1)) zH).2.count false ∧ _
    refine ⟨?_, ?_⟩
    · rw [hC, hD, hChoice, List.count_append, hCount', List.count_append]
    · rw [hC, hD, hH, hW, List.map_append, factorProd_append _ _ _ _ hLen,
        factorProd_append _ _ _ _ hLenC, factorProd_all_selected, hCount', hChoice, hFactor,
        factorProd_append _ _ _ _ hLenD]
      rw [highBlockShuffle, ← permBlock_mul]
      rw [mul_assoc (permBlock (highBlockShuffle m n r (Nat.le_of_succ_le hr))) _
          (permBlock (wordPerm crossWord)),
        ← hComm]
      simp only [mul_assoc]
      rfl

end Counting
