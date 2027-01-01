module

public import SchubertCounting.Paper.CountingPrimeChartLoop
public import SchubertCounting.Paper.CountingPrimeReaderIdx
public import SchubertCounting.Paper.CountingMembershipFP

/-!
# Reading the permutations of the input, and the insertion words

The input of the test at one prime (`Counting.primeIn`) holds the code of the triple
`(u, v; w)`. We read the rank `n` (`Counting.PrimeChart.nOf`), the values of `w₀u`, `w₀v`,
`w₀w` (`Counting.PrimeChart.pval`, for `k = 0, 1, 2`) and of their inverses
(`Counting.PrimeChart.pinv`, by search), and the letters of the insertion words
(`Counting.PrimeChart.cWord`). All are polynomial-time numbers (`Counting.PrimeChart.UFam`:
polynomial-time as a function of a context and a unary argument), and on the input of a triple
they are the values of the permutations (`Counting.PrimeChart.pval_of`,
`Counting.PrimeChart.pinv_of`) and the letters of the insertion words
(`Counting.PrimeChart.cLetters_of`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset

/-! ### Families of numbers -/

/-- A family of numbers polynomial-time in a context and a unary argument. -/
def UFam (F : List Bool → ℕ → ℕ) : Prop := UnaryFn fun q => F (pairFst q) (pairSnd q).length

variable {F G : List Bool → ℕ → ℕ} {X : List Bool → List Bool} {I J : List Bool → ℕ}

/-- A polynomial-time family evaluated at a polynomial-time context and a unary argument. -/
theorem UFam.at (hF : UFam F) (hX : X ∈ FP) (hI : UnaryFn I) : UnaryFn fun z => F (X z) (I z) :=
  coef_unary hF hX hI

/-- A family is polynomial-time if it is so at every polynomial-time context and argument. -/
theorem UFam.of (h : ∀ {X : List Bool → List Bool} {I : List Bool → ℕ}, X ∈ FP → UnaryFn I →
    UnaryFn fun z => F (X z) (I z)) : UFam F :=
  h pairFst_mem_FP UnaryFn.index

/-- Counting the numbers below a unary bound that satisfy a polynomial-time predicate. -/
theorem unary_count' {n : List Bool → ℕ} {P : List Bool → ℕ → Prop} [∀ z, DecidablePred (P z)]
    (hn : UnaryFn n) (hP : FPPred fun w => P (pairFst w) (pairSnd w).length) :
    UnaryFn fun z => ((range (n z)).filter (P z)).card :=
  (hn.count hP).of_eq fun z => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Composition with the first component of a pair is polynomial-time. -/
theorem fst_comp (hX : X ∈ FP) : (fun w => X (pairFst w)) ∈ FP := mem_FP_comp pairFst_mem_FP hX

/-- Sums of a family over a range. -/
theorem UFam.bstart (hF : UFam F) : UFam fun x j => bstart (F x) j :=
  UFam.of fun hX hI => unary_sum' hI (hF.at (fst_comp hX) UnaryFn.index)

/-- The blocks of entries. -/
theorem UFam.bidx {M : List Bool → ℕ} (hF : UFam F) (hM : UnaryFn M) :
    UFam fun x t => bidx (F x) (M x) t :=
  UFam.of fun hX hI => unary_count' (hM.comp hX) (FPPred.le
    (hF.bstart.at (fst_comp hX) (UnaryFn.index.add (UnaryFn.const 1)))
    (hI.comp pairFst_mem_FP))

/-! ### The triple -/

/-- The code of the triple in the input. -/
def tripOf (y : List Bool) : List Bool := pairFst (pairFst y)

/-- The rank read from the input. -/
noncomputable def nOf (y : List Bool) : ℕ := rk (tripOf y)

/-- The values of `w₀ u`, `w₀ v`, `w₀ w` (`k = 0, 1, 2`) read from the input. -/
noncomputable def pval (y : List Bool) (k i : ℕ) : ℕ := nOf y - 1 - ent (tripOf y) k i

/-- The values of the inverse, by search. -/
noncomputable def pinv (y : List Bool) (k j : ℕ) : ℕ := firstIdx (fun i => pval y k i = j) (nOf y)

/-- Reading the code of the triple is polynomial-time. -/
theorem tripOf_mem_FP : tripOf ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP

/-- The rank read from the input is a polynomial-time number. -/
theorem nOf_unary (hX : X ∈ FP) : UnaryFn fun z => nOf (X z) :=
  rk_unary (X := fun z => tripOf (X z)) (mem_FP_comp (g := tripOf) hX tripOf_mem_FP)

/-- The values of the permutations read from the input are polynomial-time numbers. -/
theorem pval_unary {K : List Bool → ℕ} (hX : X ∈ FP) (hK : UnaryFn K) (hI : UnaryFn I) :
    UnaryFn fun z => pval (X z) (K z) (I z) :=
  ((nOf_unary hX).sub (UnaryFn.const 1)).sub
    (ent_unary (X := fun z => tripOf (X z)) (mem_FP_comp (g := tripOf) hX tripOf_mem_FP) hK hI)

/-- The values of the inverse permutations are polynomial-time numbers. -/
theorem pinv_unary {K : List Bool → ℕ} (hX : X ∈ FP) (hK : UnaryFn K) (hJ : UnaryFn J) :
    UnaryFn fun z => pinv (X z) (K z) (J z) :=
  UnaryFn.firstIdx_of_iff (p := fun z i => pval (X z) (K z) i = J z) (nOf_unary hX)
    (FPPred.eq (pval_unary (fst_comp hX) (hK.comp pairFst_mem_FP) UnaryFn.index)
      (hJ.comp pairFst_mem_FP)) fun z j _ => by simp only [pairFst_pair, pairSnd_pair,
        List.length_replicate]

/-- The letters of the insertion word of permutation `k` of the input. -/
noncomputable def cWord (y : List Bool) (k t : ℕ) : ℕ := wlet (nOf y) (pinv y k) t

/-- The length of the insertion word of permutation `k` of the input. -/
noncomputable def cLen (y : List Bool) (k : ℕ) : ℕ := wlen (nOf y) (pinv y k)

/-- The insertion positions form a polynomial-time family. -/
theorem insP_ufam {k : ℕ} : UFam fun y j => insP (pinv y k) j :=
  UFam.of fun hX hI => unary_count' hI (FPPred.lt
    (pinv_unary (fst_comp hX) (UnaryFn.const k) UnaryFn.index)
    (pinv_unary (fst_comp hX) (UnaryFn.const k) (hI.comp pairFst_mem_FP)))

/-- The block lengths of the insertion word form a polynomial-time family. -/
theorem blen_ufam {k : ℕ} : UFam fun y j => blen (nOf y) (pinv y k) j :=
  UFam.of fun hX hI => UnaryFn.ite (FPPred.lt hI (nOf_unary hX))
    (hI.sub (insP_ufam.at hX hI)) (UnaryFn.const 0)

/-- The length of an insertion word is a polynomial-time number. -/
theorem cLen_unary {k : ℕ} (hX : X ∈ FP) : UnaryFn fun z => cLen (X z) k :=
  blen_ufam.bstart.at hX (nOf_unary hX)

/-- The block indices of the letters of an insertion word form a polynomial-time family. -/
theorem bidx_ufam {k : ℕ} : UFam fun y t => bidx (blen (nOf y) (pinv y k)) (nOf y) t :=
  blen_ufam.bidx (nOf_unary (X := fun z => z) id_mem_FP)

/-- The starting points of the blocks of an insertion word form a polynomial-time family. -/
theorem bstart_ufam {k : ℕ} : UFam fun y t => bstart (blen (nOf y) (pinv y k)) t :=
  blen_ufam.bstart

/-- The letters of the insertion words form a polynomial-time family. -/
theorem cWord_ufam {k : ℕ} : UFam fun y t => cWord y k t := by
  have hb : UnaryFn fun q => bidx (blen (nOf (pairFst q)) (pinv (pairFst q) k)) (nOf (pairFst q))
      (pairSnd q).length := bidx_ufam
  have hs : UnaryFn fun q => bstart (blen (nOf (pairFst q)) (pinv (pairFst q) k))
      (bidx (blen (nOf (pairFst q)) (pinv (pairFst q) k)) (nOf (pairFst q)) (pairSnd q).length) :=
    bstart_ufam.at pairFst_mem_FP hb
  exact (hb.sub (UnaryFn.const 1)).sub (UnaryFn.index.sub hs)

/-! ### On the input of a triple -/

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))

/-- The entries of the code of a triple are the values of its permutations. -/
theorem ent_tripleCode (hn : 0 < n) (k : Fin 3) {i : ℕ} (hi : i < n) :
    ent (tripleCode u v w) k i = (![u, v, w] k ⟨i, hi⟩).val := by
  have h := perm_tripleCode u v w hn k (Fin.cast (rk_tripleCode u v w hn).symm ⟨i, hi⟩)
  rw [perm_apply_val] at h
  simpa using h

/-- The code of the triple read from the input of the test at one prime. -/
theorem tripOf_primeIn {j : LowerPos n → LowerPos n} {d : ℕ} {E : Matrix (Fin d) (Fin d) ℤ}
    {p : ℕ} : tripOf (primeIn u v w j E p) = tripleCode u v w := by
  simp [tripOf, primeIn]

variable {y : List Bool} (hy : tripOf y = tripleCode u v w)
include hy

/-- On the input of a triple of rank `n > 0`, the rank read is `n`. -/
theorem nOf_of (hn : 0 < n) : nOf y = n := by
  rw [nOf, hy, rk_tripleCode u v w hn]

/-- **The values read are those of `w₀ u`, `w₀ v`, `w₀ w`.** -/
theorem pval_of (hn : 0 < n) (k : Fin 3) {i : ℕ} (hi : i < n) :
    pval y k i = ((Fin.revPerm * ![u, v, w] k : Equiv.Perm (Fin n)) ⟨i, hi⟩).val := by
  rw [pval, nOf_of u v w hy hn, hy, ent_tripleCode u v w hn k hi,
    Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- **The inverse values read are those of the inverses.** -/
theorem pinv_of (hn : 0 < n) (k : Fin 3) {x : ℕ} (hx : x < n) :
    pinv y k x = ((Fin.revPerm * ![u, v, w] k : Equiv.Perm (Fin n)).symm ⟨x, hx⟩).val := by
  set σ : Equiv.Perm (Fin n) := Fin.revPerm * ![u, v, w] k
  have hN := nOf_of u v w hy hn
  have h1 : pinv y k x < nOf y := by
    refine firstIdx_lt_iff.2 ⟨(σ.symm ⟨x, hx⟩).val, by rw [hN]; exact (σ.symm _).isLt, ?_⟩
    rw [pval_of u v w hy hn k (σ.symm _).isLt]
    simp [σ]
  have hlt : pinv y k x < n := lt_of_lt_of_eq h1 hN
  have hs : pval y k (pinv y k x) = x := firstIdx_spec h1
  rw [pval_of u v w hy hn k hlt] at hs
  have : σ ⟨_, hlt⟩ = ⟨x, hx⟩ := Fin.ext hs
  rw [← this, Equiv.symm_apply_apply]

/-- **The letters read are those of the insertion words.** -/
theorem cLetters_of (hn : 0 < n) (k : Fin 3) :
    (List.range (cLen y k)).map (cWord y k) =
      (insertionWord (Fin.revPerm * ![u, v, w] k)).map Fin.val := by
  rw [insertionWord_map_val _ (ai := pinv y k) fun x hx => pinv_of u v w hy hn k hx]
  unfold cLen cWord
  rw [nOf_of u v w hy hn]

end Counting.PrimeChart
