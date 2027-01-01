module

public import SchubertCounting.Paper.CountingWordsStabilizer

/-!
# The shears of §2.4 for the insertion word

For `z ≤ a` in `S_n`, take the insertion reduced word of `a` and scan it backwards from `z`.
The scan selects the positive subexpression of Marsh and Rietsch [MR04, Lemma 3.5]: it ends at
the identity, the selected word is a reduced word for `z`, there are `ℓ(a) - ℓ(z)` omissions,
and the forward reading records one shear `I + x_j E_{cp}` per omission, with root `(p, c)`
satisfying `p < c` (`insertion_shears`).
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- `z ≤ a` is `z` below the product of the insertion word of `a`. -/
theorem bruhatLE_wordProd_insertionWord {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    (permutationCoxeterSystem n).BruhatLE z
      ((permutationCoxeterSystem n).wordProd (insertionWord a)) := by
  rwa [wordProd_insertionWord]

/-- **The backwards scan and the shears for the insertion word (§2.4).** For `z ≤ a`, the
backwards scan of the insertion word of `a` from `z` ends at the identity and selects a reduced
word for `z`; the selected subexpression is positive and distinguished; there are
`ℓ(a) - ℓ(z)` omissions, hence `ℓ(a) - ℓ(z)` shears, and every root `(p, c)` has `p < c`. -/
theorem insertion_shears (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    (backwardScan (insertionWord a) z).1 = 1 ∧
    (permutationCoxeterSystem n).IsReduced (scanSubexpr (insertionWord a) z).selectedWord ∧
    (permutationCoxeterSystem n).wordProd (scanSubexpr (insertionWord a) z).selectedWord = z ∧
    (IsDistinguished (permutationCoxeterSystem n) (scanSubexpr (insertionWord a) z) ∧
      IsPositive (permutationCoxeterSystem n) (scanSubexpr (insertionWord a) z)) ∧
    (backwardScan (insertionWord a) z).2.count false =
      (permutationCoxeterSystem n).length a - (permutationCoxeterSystem n).length z ∧
    (shearRoots (insertionWord a) z).length =
      (permutationCoxeterSystem n).length a - (permutationCoxeterSystem n).length z ∧
    ∀ r ∈ shearRoots (insertionWord a) z, r.1 < r.2 := by
  have hred := isReduced_insertionWord a
  have hz' := bruhatLE_wordProd_insertionWord hz
  have hprod := wordProd_insertionWord a
  refine ⟨backwardScan_fst_eq_one hred hz', isReduced_scan_selectedWord hred hz',
    wordProd_scan_selectedWord hred hz', ⟨(scanSubexpr_eq hred hz').2.1,
      (scanSubexpr_eq hred hz').2.2.1⟩, ?_, ?_, fun r hr => lt_of_mem_shearRoots hred hz' hr⟩
  · rw [count_false_scan hred hz', hprod]
  · rw [length_shearRoots hred hz', hprod]

end Counting
