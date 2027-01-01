module

public import SchubertCounting.Paper.CountingFPMagnusMatrix
public import SchubertCounting.LinearProgramming.Matrix.BareissFP

/-!
# Gram determinant tests on Magnus column codes

A basis is written with a slot for each dimension of its ambient space. A candidate extends the
basis if the Gram determinant is nonzero. Fraction-free elimination computes the determinant
at a width that bounds the squared bordered minors.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- A fixed-width list of integer vectors, with its length in a unary header. -/
def magBasisCode (W : ℕ) {n : ℕ} (B : List (Fin n → ℤ)) : List Bool :=
  ucode (n + 1) B.length ++
    (List.range n).flatMap fun i => vecStr W (padVec (B.getD i 0)) n

/-- The basis length read from the code, bounded by the number of dimensions. -/
def magBasisSize (n : ℕ) (b : List Bool) : ℕ := min (uval b) n

/-- A column read from a basis code. -/
def magBasisAt (W n : ℕ) (b : List Bool) (i : ℕ) : List Bool :=
  blockOf (n * W) (b.drop (n + 1)) i

/-- The basis code has one column slot per dimension. -/
theorem length_magBasisCode (W : ℕ) {n : ℕ} (B : List (Fin n → ℤ)) (hB : B.length ≤ n) :
    (magBasisCode W B).length = n + 1 + n * (n * W) := by
  rw [magBasisCode, List.length_append, length_ucode (by omega)]
  exact congrArg (fun r => n + 1 + r) (length_flatMap_range_const _ _ _ fun i => by
    exact length_flatMap_range_const _ _ _ fun _ => length_word _ _)

/-- The length in the header is the number of basis vectors. -/
theorem magBasisSize_code (W : ℕ) {n : ℕ} (B : List (Fin n → ℤ)) (hB : B.length ≤ n) :
    magBasisSize n (magBasisCode W B) = B.length := by
  rw [magBasisSize, magBasisCode, uval_ucode_append (by omega), Nat.min_eq_left hB]

/-- Reading a column of a basis gives its integer vector code. -/
theorem magBasisAt_code {W n i : ℕ} (B : List (Fin n → ℤ)) (hB : B.length ≤ n) (hi : i < n) :
    magBasisAt W n (magBasisCode W B) i = vecStr W (padVec (B.getD i 0)) n := by
  rw [magBasisAt, magBasisCode, List.drop_left' (length_ucode (by omega))]
  exact blockOf_flatMap
    (fun _ => length_flatMap_range_const _ _ _ fun _ => length_word _ _) n i hi

/-- Row `i` of the matrix with a candidate appended to the current basis. -/
def augMagCol (W n : ℕ) (b c : List Bool) (i : ℕ) : List Bool :=
  if i = magBasisSize n b then c else magBasisAt W n b i

private theorem augMagCol_code {W n i : ℕ} (B : List (Fin n → ℤ)) (hB : B.length ≤ n)
    (c : Fin n → ℤ) (hi : i < B.length + 1) :
    augMagCol W n (magBasisCode W B) (vecStr W (padVec c) n) i =
      vecStr W (padVec ((B ++ [c]).getD i 0)) n := by
  rw [augMagCol, magBasisSize_code W B hB]
  split_ifs with h
  · subst i
    simp [List.getD]
  · rw [magBasisAt_code B hB (by omega), List.getD_append _ _ _ _ (by omega)]

/-- The Gram matrix of the list with its candidate included. -/
def magGramS (W n : ℕ) (b c : List Bool) : List Bool :=
  let m := magBasisSize n b + 1
  (List.range (m * m)).flatMap fun t =>
    intDotS W n (augMagCol W n b c (t / m)) (augMagCol W n b c (t % m))

private theorem magGramS_eq {W n : ℕ} (B : List (Fin n → ℤ)) (hB : B.length ≤ n)
    (c : Fin n → ℤ) :
    magGramS W n (magBasisCode W B) (vecStr W (padVec c) n) =
      matStr W (gram (rowsOf (B ++ [c])) n) (B.length + 1) (B.length + 1) := by
  rw [magGramS, magBasisSize_code W B hB]
  refine flatMap_range_eq_vecStr fun t ht => ?_
  have hm : 0 < B.length + 1 := by omega
  rw [augMagCol_code B hB c ((Nat.div_lt_iff_lt_mul hm).2 ht),
    augMagCol_code B hB c (Nat.mod_lt _ hm), intDotS_vecStr]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowsOf, j.isLt]

/-- A bound exponent for Gram entries in the Magnus computation. -/
def magGramExp (n : ℕ) : ℕ := n + 2 * (n * n)

/-- A width for the square of the bordered-minor bound of the Gram matrix. -/
def magWidth (n : ℕ) : ℕ := 2 * ((n + 2) * (n + 2 + (magGramExp n + 1))) + 2

/-- Word columns at the searched degrees are bounded by a common power of two. -/
theorem abs_magWordCol_le {g : ℕ} (x : List (Fin g × Bool)) (w : List (Fin g))
    (hw : w.length ≤ x.length + 1) (i : Fin (x.length + 1)) :
    |wordCol x w i| ≤ (2 : ℤ) ^ ((x.length + 1) * (x.length + 1)) := by
  let n := x.length + 1
  have hn : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc |wordCol x w i| ≤ (n : ℤ) ^ w.length := abs_wordCol_le x w i
    _ ≤ (2 ^ n : ℤ) ^ n := (pow_le_pow_left₀ (by positivity) hn _).trans
      (pow_le_pow_right₀ (by exact_mod_cast (Nat.one_le_two_pow (n := n))) hw)
    _ = _ := by rw [← pow_mul]

private theorem abs_magGram_le {n : ℕ} {B : List (Fin n → ℤ)}
    (hB : ∀ b ∈ B, ∀ i, |b i| ≤ (2 : ℤ) ^ (n * n)) (a b : ℕ) :
    |gram (rowsOf B) n a b| ≤ (2 : ℕ) ^ magGramExp n := by
  have hn : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h := abs_gram_rowsOf_le (by positivity) hB a b
  push_cast
  calc |gram (rowsOf B) n a b| ≤ n * (2 ^ (n * n) : ℤ) ^ 2 := h
    _ ≤ 2 ^ n * (2 ^ (n * n) : ℤ) ^ 2 := by gcongr
    _ = _ := by rw [magGramExp, ← pow_mul, ← pow_add, Nat.mul_comm (n * n) 2]

private theorem pow_magWidth {n m : ℕ} (hm : m ≤ n + 1) :
    (minorBound m (2 ^ magGramExp n) : ℤ) ^ 2 < 2 ^ (magWidth n - 1) := by
  let e := n + 2 + (magGramExp n + 1)
  have ha : m + 1 ≤ (2 : ℕ) ^ (n + 2) := (by omega : m + 1 ≤ n + 2).trans
    Nat.lt_two_pow_self.le
  have hb : (2 : ℕ) ^ magGramExp n + 1 ≤ 2 ^ (magGramExp n + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := magGramExp n)
    omega
  have he : (m + 1) * (2 ^ magGramExp n + 1) ≤ 2 ^ e := by
    exact (Nat.mul_le_mul ha hb).trans_eq ((pow_add 2 _ _).symm)
  have hpow : minorBound m (2 ^ magGramExp n) ≤ 2 ^ ((n + 2) * e) := by
    unfold minorBound
    rw [Nat.mul_comm (n + 2), pow_mul]
    exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have hsq : (minorBound m (2 ^ magGramExp n) : ℤ) ^ 2 ≤ 2 ^ (2 * ((n + 2) * e)) := by
    rw [Nat.mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ (Int.natCast_nonneg _) (by exact_mod_cast hpow) 2
  exact hsq.trans_lt (pow_lt_pow_right₀ (by norm_num) (by dsimp [magWidth, e]; omega))

/-- A fixed-width word is nonzero if it differs from the all-zero word. -/
def magWordNZ (v : List Bool) : Bool := decide (v ≠ word v.length 0)

/-- The zero test reads the integer value when it fits. -/
theorem magWordNZ_word {W : ℕ} {a : ℤ} (ha : Fits W a) :
    magWordNZ (word W a) = true ↔ a ≠ 0 := by
  rw [magWordNZ, decide_eq_true_eq, length_word]
  exact not_congr ⟨fun h => by
    have := congrArg wordInt h
    rwa [wordInt_word ha, wordInt_word (fits_zero W)] at this, fun h => by rw [h]⟩

/-- Test independence by fraction-free elimination of the Gram matrix. -/
def magIndepS (W n : ℕ) (b c : List Bool) : Bool :=
  let m := magBasisSize n b + 1
  magWordNZ (pivotStr W m m (loopN (bareissStrStep W m) m (magGramS W n b c)))

/-- The independence test on codes agrees with the integer Gram determinant test. -/
theorem magIndepS_eq {n : ℕ} (B : List (Fin n → ℤ)) (c : Fin n → ℤ)
    (hi : IndepList B)
    (hB : ∀ b ∈ B ++ [c], ∀ i, |b i| ≤ (2 : ℤ) ^ (n * n)) :
    magIndepS (magWidth n) n (magBasisCode (magWidth n) B)
      (vecStr (magWidth n) (padVec c) n) = indepTest B c := by
  have hn := length_le_of_indepList hi
  let H := gram (rowsOf (B ++ [c])) n
  let m := B.length + 1
  have hm : m ≤ n + 1 := Nat.succ_le_succ hn
  have hU : ∀ a < m, ∀ b < m, |H a b| ≤ (2 : ℕ) ^ magGramExp n := fun a _ b _ =>
    abs_magGram_le hB a b
  have hprev : ∀ l, 1 ≤ l → l < m → leadMinor H l ≠ 0 := fun l _ hl =>
    (gram_leadMinor_pos ((rowsIndep_congr (fun a ha j => rowsOf_append ha j)).2 hi) (by omega)).ne'
  have hw := pow_magWidth hm
  have hminor : (bareiss H m).2 = leadMinor H m := (bareiss_int_eq_borderedMinor H m hprev).2
  have hfit : Fits (magWidth n) (leadMinor H m) := by
    have h := abs_leadMinor_le_minorBound le_rfl hU
    have h1 : (1 : ℤ) ≤ minorBound m (2 ^ magGramExp n) := by
      exact_mod_cast one_le_minorBound m (2 ^ magGramExp n)
    have h2 : (minorBound m (2 ^ magGramExp n) : ℤ) ≤
        (minorBound m (2 ^ magGramExp n) : ℤ) ^ 2 := by nlinarith
    exact h.trans_lt (h2.trans_lt hw)
  unfold magIndepS indepTest
  rw [magBasisSize_code _ B hn, magGramS_eq B hn c]
  change magWordNZ (pivotStr _ m m (loopN (bareissStrStep _ m) m (matStr _ H m m))) =
    decide ((bareiss H m).2 ≠ 0)
  rw [bareissStrLoop_eq (s := m) le_rfl hU hprev hw, pivotStr_matStr le_rfl, ← bareiss_snd, hminor]
  exact Bool.eq_iff_iff.2 ((magWordNZ_word hfit).trans decide_eq_true_iff.symm)

section Polytime

variable {W N I : List Bool → ℕ} {B C : List Bool → List Bool}

/-- The common integer work width is polynomial in the number of states. -/
theorem magWidth_unary (hN : UnaryFn N) : UnaryFn fun q => magWidth (N q) := by
  have he := hN.add ((UnaryFn.const 2).mul (hN.mul hN))
  have hm := hN.add (UnaryFn.const 2)
  exact ((UnaryFn.const 2).mul (hm.mul (hm.add (he.add (UnaryFn.const 1))))).add (UnaryFn.const 2)

/-- The number of stored vectors is a polynomial-time unary number. -/
theorem magBasisSize_unary (hN : UnaryFn N) (hB : B ∈ FP) :
    UnaryFn fun q => magBasisSize (N q) (B q) :=
  (uval_unary hB).min hN

/-- A column can be read from the basis in polynomial time. -/
theorem magBasisAt_FP (hW : UnaryFn W) (hN : UnaryFn N) (hB : B ∈ FP) (hI : UnaryFn I) :
    (fun q => magBasisAt (W q) (N q) (B q) (I q)) ∈ FP :=
  blockOf_mem_FP (hN.mul hW) (drop_mem_FP hB (hN.add (UnaryFn.const 1))) hI

private theorem augMagCol_FP (hW : UnaryFn W) (hN : UnaryFn N) (hB : B ∈ FP) (hC : C ∈ FP)
    (hI : UnaryFn I) :
    (fun q => augMagCol (W q) (N q) (B q) (C q) (I q)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq hI (magBasisSize_unary hN hB)) hC
    (magBasisAt_FP hW hN hB hI)

private theorem magGramS_FP (hW : UnaryFn W) (hN : UnaryFn N) (hB : B ∈ FP) (hC : C ∈ FP) :
    (fun q => magGramS (W q) (N q) (B q) (C q)) ∈ FP := by
  have hm := (magBasisSize_unary hN hB).add (UnaryFn.const 1)
  have hm' := hm.comp pairFst_mem_FP
  have hW' := hW.comp pairFst_mem_FP
  have hN' := hN.comp pairFst_mem_FP
  have hB' := mem_FP_comp pairFst_mem_FP hB
  have hC' := mem_FP_comp pairFst_mem_FP hC
  exact flatMap_range_mem_FP' (hm.mul hm)
    (intDotS_FP hW' hN' (augMagCol_FP hW' hN' hB' hC' (UnaryFn.idx.div hm'))
      (augMagCol_FP hW' hN' hB' hC' (UnaryFn.idx.mod hm')))

/-- Testing a stored integer word against zero is polynomial-time. -/
theorem magWordNZ_FP {X : List Bool → List Bool} (hX : X ∈ FP) :
    FPPred fun q => magWordNZ (X q) = true :=
  (FPPred.eqString hX (WordFn.zero (UnaryFn.length hX))).not.of_iff fun q => by
    simp [magWordNZ]

/-- The coded Gram determinant test is polynomial-time. -/
theorem magIndepS_FP (hW : UnaryFn W) (hN : UnaryFn N) (hB : B ∈ FP) (hC : C ∈ FP) :
    FPPred fun q => magIndepS (W q) (N q) (B q) (C q) = true := by
  have hm := (magBasisSize_unary hN hB).add (UnaryFn.const 1)
  have hG := magGramS_FP hW hN hB hC
  have hlen (q : List Bool) : (magGramS (W q) (N q) (B q) (C q)).length =
      (magBasisSize (N q) (B q) + 1) * (magBasisSize (N q) (B q) + 1) * W q :=
    length_flatMap_range_const _ _ _ fun _ =>
      length_sumWords (fun _ => by rw [length_wmul, length_blockOf]) _
  exact magWordNZ_FP (pivotStr_mem_FP hW hm hm (bareissStrLoop_mem_FP hW hm hm hG hlen))

end Polytime

end CanonFP
end Counting
