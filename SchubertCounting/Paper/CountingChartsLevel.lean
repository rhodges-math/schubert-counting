module

public import SchubertCounting.Paper.CountingChartsRecords

/-!
# Observations of the last insertion block (recovery of the chart parameters)

Consider a word `word' ++ s_{m-1} ⋯ s_{m-c}` whose first part uses letters below `s_{m-1}`, and the
product `G` of the factors of Construction 2.22 along the choices of the backwards scan from `y`,
which is assumed to end at the identity. Then `G = X P_y` with `X` lower unitriangular
(`factorProd_scan_eq`), so column `t` of `G` has pivot `y t`. At the start `p = m - d` of a record,
the prefix solve through `p` on the rows `y 0, …, y p` has in row `m` of its column `p` the product
`λ_p` of the parameters at the omissions among the first `d` letters of the block
(`solveCols_level`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- **The lower description.** If the backwards scan of a word from `y` ends at the identity, the
product of the factors of Construction 2.22 along its choices is `X P_y` with `X` lower
unitriangular.
-/
theorem factorProd_scan_eq (word : List (Fin (n - 1))) (y : Equiv.Perm (Fin n))
    (hy : (backwardScan word y).1 = 1) (q : ℕ → Q) :
    ∃ X, IsLowerUni X ∧ factorProd word (backwardScan word y).2 q = X * permBlock y := by
  have hX := isLowerUni_shearList_scan word y q
  have := scan_permBlock_mul_factorProd word y q
  rw [hy] at hX this
  rw [permBlock_one, Matrix.one_mul] at this
  exact ⟨_, hX, this⟩

/-- The columns of `X P_y`, `X` lower unitriangular, have the pivots `y`. -/
theorem hasPivots_prefixCols {X : Matrix (Fin n) (Fin n) Q} (hX : IsLowerUni X)
    (y : Equiv.Perm (Fin n)) (l : ℕ) (hl : l ≤ n) :
    HasPivots (prefixCols (X * permBlock y) l hl) (y ∘ Fin.castLE hl) := by
  refine ⟨fun t => ?_, fun r t h => ?_⟩
  · simp only [prefixCols, Matrix.submatrix_apply, id, Function.comp_apply, mul_permBlock_apply]
    exact hX.2 _
  · simp only [prefixCols, Matrix.submatrix_apply, id, mul_permBlock_apply]
    exact hX.1 _ _ h

/-- `diagFactor` is `1` at the end of the choices and at an omission. -/
theorem diagFactor_drop_eq_one {cs : List Bool} {d : ℕ}
    (h : d = cs.length ∨ ∃ hd : d < cs.length, cs[d] = false) :
    (diagFactor (cs.drop d) : Q) = 1 := by
  rcases h with rfl | ⟨hd, hf⟩
  · simp [diagFactor]
  · rw [List.drop_eq_getElem_cons hd, hf, diagFactor]

/-- **Observation at a record of the last block.** With `p = m - d` the start of a record
(`d = c`, or the letter `s_{m-1-d}` omitted), the block in row `m` of column `p` of the prefix
solve through `p` on the pivot rows is `λ_p`, the product of the parameters at the omissions
among the first `d` letters of the block. -/
theorem solveCols_level (word' : List (Fin (n - 1))) (m : Fin n) (c : ℕ) (hc : c ≤ m.val)
    (hm : 0 < m.val) (hw : ∀ i ∈ word', i.val + 1 < m.val) (y : Equiv.Perm (Fin n))
    (hy : (backwardScan (word' ++ descBlock m c hc) y).1 = 1) (q : ℕ → Q) (d : ℕ) (hd : d ≤ c)
    (hrec : d = c ∨ ∃ h : d < (backwardScan (descBlock m c hc) y).2.length,
      (backwardScan (descBlock m c hc) y).2[d] = false) :
    solveCols (prefixCols (factorProd (word' ++ descBlock m c hc)
        (backwardScan (word' ++ descBlock m c hc) y).2 q) (m.val - d + 1) (by omega))
        (y ∘ Fin.castLE (by omega)) m ⟨m.val - d, by omega⟩ =
      prodOmit ((backwardScan (descBlock m c hc) y).2.take d)
        fun j => q (j + (backwardScan word' (backwardScan (descBlock m c hc) y).1).2.count
          false) := by
  set csb := (backwardScan (descBlock m c hc) y).2
  set cs' := (backwardScan word' (backwardScan (descBlock m c hc) y).1).2
  have hlenb : csb.length = c := by rw [length_backwardScan, length_descBlock]
  have hlen' : cs'.length = word'.length := length_backwardScan _ _
  obtain ⟨X, hX, hG⟩ := factorProd_scan_eq _ y hy q
  have hsplit : factorProd (word' ++ descBlock m c hc)
      (backwardScan (word' ++ descBlock m c hc) y).2 q =
      factorProd word' cs' q * factorProd (descBlock m c hc) csb
        fun j => q (j + cs'.count false) := by
    rw [backwardScan_append]
    exact factorProd_append _ _ _ _ hlen' q
  have hfix : FixesOutside (m.val - 1) (factorProd word' cs' q) :=
    fixesOutside_factorProd _ _ _ (fun i hi => by have := hw i hi; omega) _
  have hrow : ∀ t, factorProd (word' ++ descBlock m c hc)
      (backwardScan (word' ++ descBlock m c hc) y).2 q m t =
      factorProd (descBlock m c hc) csb (fun j => q (j + cs'.count false)) m t := by
    intro t
    rw [hsplit, mul_apply_of_fixesOutside hfix _ _ _ (by omega)]
  have hpiv := hasPivots_prefixCols hX y (m.val - d + 1) (by omega)
  rw [← hG] at hpiv
  have hinj : Function.Injective (y ∘ Fin.castLE (show m.val - d + 1 ≤ n by omega)) :=
    y.injective.comp (Fin.castLE_injective _)
  rw [solveCols_apply_of_pivots hpiv hinj m _ fun t ht => ?_]
  · simp only [prefixCols, Matrix.submatrix_apply, id]
    rw [hrow]
    have := factorProd_descBlock_row m c d hc hd csb hlenb (fun j => q (j + cs'.count false))
    rw [Fin.castLE_mk] at *
    rw [this, diagFactor_drop_eq_one (hrec.imp (fun h => h.trans hlenb.symm) id), mul_one]
  · simp only [prefixCols, Matrix.submatrix_apply, id]
    rw [hrow]
    set t' := Fin.castLE (show m.val - d + 1 ≤ n by omega) t
    have ht' : t'.val ≤ m.val - d := by simp [t']; omega
    rcases Nat.lt_or_ge t'.val (m.val - c) with h | h
    · exact factorProd_descBlock_row_lt m c hc csb _ t' h
    · exfalso
      simp only [Function.comp_apply] at ht
      have hne : t'.val ≠ m.val - d := by
        intro e
        have h2 : Fin.castLE (show m.val - d + 1 ≤ n by omega) t =
            Fin.castLE (show m.val - d + 1 ≤ n by omega) ⟨m.val - d, by omega⟩ :=
          Fin.ext (by simpa [t'] using e)
        rw [h2] at ht
        exact lt_irrefl _ ht
      rcases hrec with rfl | ⟨hd', hf⟩
      · omega
      · have := (scan_descBlock y c m hc).2.2.2 d hd' hf t' h (by omega)
        exact absurd ht (not_lt.mpr this.le)

end Counting
