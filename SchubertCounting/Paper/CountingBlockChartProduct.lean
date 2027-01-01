module

public import SchubertCounting.Paper.CountingBlockHighProduct

/-! # The two component matrices in an opposite block-sum chart -/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q]

/-- Include the component low-block matrix first, in the ambient index order. -/
def lowPrefixChartMatrix {m n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin (m + n)) (Fin (m + n)) Q :=
  (prefixChartMatrix m A).submatrix (finCongr (Nat.add_comm m n)) (finCongr (Nat.add_comm m n))

private theorem factorProd_castPrefixLetter_to_sum {m k N : ℕ} (h : m + k = N) (hm : m ≤ N)
    (word : List (Fin (m - 1))) (choices : List Bool) (q : ℕ → Q) :
    factorProd (word.map (castPrefixLetter hm)) choices q =
      (prefixChartMatrix k (factorProd word choices q)).submatrix (finCongr h.symm)
        (finCongr h.symm) := by
  subst N
  change factorProd (word.map (castBlockLetter (n := k))) choices q =
    prefixChartMatrix k (factorProd word choices q)
  exact factorProd_castBlockLetter word choices q

private theorem factorProd_lowPrefix {m n : ℕ} (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    factorProd (word.map (castPrefixLetter (Nat.le_add_left n m))) choices q =
      lowPrefixChartMatrix (m := m) (factorProd word choices q) :=
  factorProd_castPrefixLetter_to_sum (Nat.add_comm n m) (Nat.le_add_left n m) word choices q

/-- The chart matrix is a product of the component second block, the selected shuffle permutation,
and the component first block, in that parameter order. -/
theorem paramCount_chartMatrix_opposite_blockSum {m n : ℕ}
    (u w : Equiv.Perm (Fin m)) (U W : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let aL : Equiv.Perm (Fin n) := Fin.revPerm * U
    let zL : Equiv.Perm (Fin n) := Fin.revPerm * W
    let aH : Equiv.Perm (Fin m) := Fin.revPerm * u
    let zH : Equiv.Perm (Fin m) := Fin.revPerm * w
    paramCount a z = paramCount aL zL + paramCount aH zH ∧
      chartMatrix a z q =
      lowPrefixChartMatrix (chartMatrix aL zL q) * permBlock (highBlockShuffle m n m le_rfl) *
        prefixChartMatrix n (chartMatrix aH zH (fun j => q (j + paramCount aL zL))) := by
  intro a z aL zL aH zH
  let lowWord := insertionWord aL
  let L := lowWord.map (castPrefixLetter (Nat.le_add_left n m))
  let H := highInsertionWord u U m le_rfl
  have hH : H = (List.ofFn fun j : Fin m =>
      descBlock (Fin.addNat j n) n (Nat.le_add_left n j.val) ++
        (insertionBlock aH j).map (castBlockLetter (n := n))).flatten := by
    unfold H highInsertionWord
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact insertionBlock_opposite_blockSum_high u U j
  have hWord : insertionWord a = L ++ H := by
    rw [hH]
    exact insertionWord_opposite_blockSum u U
  have hLowChoice : (backwardScan L (backwardScan H z).1).2 = (backwardScan lowWord zL).2 :=
    (backwardScan_castPrefix_agreement (Nat.le_add_left n m) (Fin.castLE (Nat.le_add_left n m))
      (fun _ _ h => h) n lowWord (fun l _ => (letterRight l).isLt) (backwardScan H z).1 zL
      (fun j _ => highInsertionWord_low_state u w U W j)).1
  have hChoices : (backwardScan (insertionWord a) z).2 =
      (backwardScan lowWord zL).2 ++ (backwardScan H z).2 := by
    rw [hWord, backwardScan_append_parts, hLowChoice]
  have hLenLow : (backwardScan lowWord zL).2.length = L.length := by
    simp only [L, List.length_map, length_backwardScan]
  have hHigh (j : Fin m) (hj : j.val < m) : z (Fin.castAdd n j) = Fin.addNat (zH j) n :=
    opposite_blockSum_left w W j
  have hLow (j : Fin n) :
      z (lowPanelPosition m le_rfl j) = Fin.castLE (Nat.le_add_left n m) (zL j) :=
    opposite_blockSum_right w W j
  let qp (i : ℕ) := q (i + paramCount aL zL)
  obtain ⟨hCount, hFact⟩ := factorProd_highInsertionWord u U m le_rfl z zH zL hHigh hLow qp
  refine ⟨?_, ?_⟩
  · change (backwardScan (insertionWord a) z).2.count false =
      (backwardScan lowWord zL).2.count false + (backwardScan (insertionWord aH) zH).2.count false
    rw [hChoices, List.count_append]
    exact congrArg ((backwardScan lowWord zL).2.count false + ·) hCount
  · change factorProd (insertionWord a) (backwardScan (insertionWord a) z).2 q = _
    rw [hChoices, hWord, factorProd_append _ _ _ _ hLenLow, factorProd_lowPrefix]
    change lowPrefixChartMatrix (chartMatrix aL zL q) * factorProd H (backwardScan H z).2 qp = _
    rw [hFact, factorProd_castBlockLetter]
    simp only [chartMatrix, scanChoices, mul_assoc]
    rfl

/-- The chart matrix is a product of the component second block, the selected shuffle permutation,
and the component first block, in that parameter order. -/
theorem chartMatrix_opposite_blockSum_product {m n : ℕ}
    (u w : Equiv.Perm (Fin m)) (U W : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    let a : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm u U
    let z : Equiv.Perm (Fin (m + n)) := Fin.revPerm * blockSumPerm w W
    let aL : Equiv.Perm (Fin n) := Fin.revPerm * U
    let zL : Equiv.Perm (Fin n) := Fin.revPerm * W
    let aH : Equiv.Perm (Fin m) := Fin.revPerm * u
    let zH : Equiv.Perm (Fin m) := Fin.revPerm * w
    chartMatrix a z q =
      lowPrefixChartMatrix (chartMatrix aL zL q) * permBlock (highBlockShuffle m n m le_rfl) *
        prefixChartMatrix n (chartMatrix aH zH (fun j => q (j + paramCount aL zL))) :=
  (paramCount_chartMatrix_opposite_blockSum u w U W q).2

/-- The omission count of the opposite block sum is the sum of the two component
omission counts. -/
theorem paramCount_opposite_blockSum {m n : ℕ}
    (u w : Equiv.Perm (Fin m)) (U W : Equiv.Perm (Fin n)) :
    paramCount (Fin.revPerm * blockSumPerm u U) (Fin.revPerm * blockSumPerm w W) =
      paramCount (Fin.revPerm * U) (Fin.revPerm * W) +
        paramCount (Fin.revPerm * u) (Fin.revPerm * w) :=
  (paramCount_chartMatrix_opposite_blockSum u w U W (fun _ => (0 : ℤ))).1

end Counting
