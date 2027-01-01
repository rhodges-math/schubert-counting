module

public import SchubertCounting.Paper.CountingFPMagnusBasis
public import SchubertCounting.SkewFields.MagnusCompare

/-!
# Least-degree detection in the Magnus expansion

The first row is tested on the column bases at successive positive degrees. Tests after spelling
a prefix use the row reached by that prefix. The arithmetic width is large enough to distinguish
each nonzero coefficient from zero.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-- Row reached from the first unit row after a monomial prefix. -/
def magRow {g : ℕ} (x : List (Fin g × Bool)) (p : List (Fin g)) : Fin (x.length + 1) → ℤ :=
  firstRow x ᵥ* (p.map (magnusMat x)).prod

/-- The initial row is the first unit row. -/
theorem magRow_nil {g : ℕ} (x : List (Fin g × Bool)) : magRow x [] = firstRow x := by
  simp [magRow]

/-- Extending a prefix multiplies its row by the transition matrix. -/
theorem magRow_snoc {g : ℕ} (x : List (Fin g × Bool)) (p : List (Fin g)) (j : Fin g) :
    magRow x (p ++ [j]) = magRow x p ᵥ* magnusMat x j := by
  simp only [magRow, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, vecMul_vecMul]

/-- Applying the row of a prefix to a suffix column evaluates the concatenation. -/
theorem magRow_dot {g : ℕ} (x : List (Fin g × Bool)) (p u : List (Fin g)) :
    magRow x p ⬝ᵥ wordCol x u = wordCol x (p ++ u) 0 := by
  rw [magRow, wordCol, ← dotProduct_mulVec, mulVec_mulVec, ← List.prod_append,
    ← List.map_append, firstRow_dot, wordCol]

/-- Every entry read after a prefix and suffix of total length within the search bound fits. -/
theorem fits_magRow_dot {g : ℕ} (x : List (Fin g × Bool)) (p u : List (Fin g))
    (h : p.length + u.length ≤ x.length + 1) :
    Fits (magWidth (x.length + 1)) (magRow x p ⬝ᵥ wordCol x u) := by
  rw [magRow_dot]
  refine fits_of_abs_le_two_pow (abs_magWordCol_le x (p ++ u) (by simpa using h) 0) ?_
  let n := x.length + 1
  have he : n * n ≤ (n + 2) * (n + 2 + (magGramExp n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  change n * n + 2 ≤ 2 * ((n + 2) * (n + 2 + (magGramExp n + 1))) + 2
  omega

/-- The first unit row on codes. -/
def magFirstRow (W n : ℕ) : List Bool :=
  (List.range n).flatMap fun i => word W (if i = 0 then 1 else 0)

/-- The first unit row code agrees with the initial Magnus row. -/
theorem magFirstRow_code (W : ℕ) {g : ℕ} (x : List (Fin g × Bool)) :
    magFirstRow W (x.length + 1) = vecStr W (padVec (firstRow x)) (x.length + 1) := by
  refine flatMap_range_eq_vecStr fun i hi => ?_
  simp [padVec, hi, firstRow, Fin.ext_iff]

/-- Whether the row detects a nonzero coefficient at the given degree. -/
def magHasS (W g : ℕ) (x : List Bool) (n m : ℕ) (r : List Bool) : Bool :=
  let b := magBasisS W g x n m
  let k := magBasisSize n b
  decide (firstIdx (fun i => magWordNZ (intDotS W n r (magBasisAt W n b i)) = true) k < k)

/-- The row detects a nonzero coefficient exactly when it pairs nontrivially with a basis column. -/
theorem magHasS_code {g D m : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (p : List (Fin g)) (hm : p.length + m ≤ x.length + 1) :
    magHasS (magWidth (x.length + 1)) g (wordCode g D x) (x.length + 1) m
      (vecStr (magWidth (x.length + 1)) (padVec (magRow x p)) (x.length + 1)) =
      degTest x (magRow x p) m := by
  let B := colBasis x m
  let n := x.length + 1
  let W := magWidth n
  have hB : B.length ≤ n := length_colBasis_le _ _
  rw [Bool.eq_iff_iff, magHasS]
  dsimp only
  rw [magBasisS_code x hx (by omega), magBasisSize_code _ B hB,
    decide_eq_true_eq, firstIdx_lt_iff, degTest, List.any_eq_true]
  have he (i : ℕ) (hi : i < B.length) :
      magWordNZ (intDotS W n (vecStr W (padVec (magRow x p)) n)
        (magBasisAt W n (magBasisCode W B) i)) = true ↔ magRow x p ⬝ᵥ B[i] ≠ 0 := by
    rw [magBasisAt_code B hB (hi.trans_le hB), List.getD_eq_getElem _ _ hi, intDotS_vecStr]
    obtain ⟨u, hu, he⟩ := mem_colBasis (List.getElem_mem hi)
    rw [he, magWordNZ_word (fits_magRow_dot x p u (by omega))]
  constructor
  · rintro ⟨i, hi, hne⟩
    exact ⟨B[i], List.getElem_mem hi, bne_iff_ne.2 ((he i hi).1 hne)⟩
  · rintro ⟨b, hb, hne⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    exact ⟨i, hi, (he i hi).2 (bne_iff_ne.1 hne)⟩

/-- The index one below the least nonzero positive degree, or the word length. -/
def magFirstS (g D : ℕ) (x : List Bool) : ℕ :=
  let L := wlenS g D x
  let n := L + 1
  let W := magWidth n
  firstIdx (fun i => magHasS W g x n (i + 1) (magFirstRow W n) = true) L

/-- The first nonzero degree on codes agrees with the basis tests. -/
theorem magFirstS_code {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D) :
    magFirstS g D (wordCode g D x) =
      firstIdx (fun i => degTest x (firstRow x) (i + 1) = true) x.length := by
  rw [magFirstS]
  dsimp only
  rw [wlenS_wordCode x hx, magFirstRow_code]
  refine firstIdx_congr fun i hi => ?_
  have h := magHasS_code x hx [] (m := i + 1) (by simp; omega)
  rw [magRow_nil] at h
  rw [h]

/-- The first test detects the least positive degree with a nonzero coefficient. -/
theorem magFirstS_min {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D)
    (h : (posDegs x).Nonempty) : magFirstS g D (wordCode g D x) + 1 = (posDegs x).min' h := by
  let m := (posDegs x).min' h
  have hm := Finset.min'_mem _ h
  change m ∈ posDegs x at hm
  simp only [posDegs, Finset.mem_filter, Finset.mem_Icc] at hm
  rw [magFirstS_code x hx, firstIdx_eq_of (r := m - 1) (by omega)]
  · omega
  · intro i hi htest
    have hmem : i + 1 ∈ posDegs x := by
      simp only [posDegs, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, htest⟩
    exact (not_le.2 (show i + 1 < m by omega)) (Finset.min'_le _ _ hmem)
  · intro _
    simpa only [show m - 1 + 1 = m by omega] using hm.2

/-- The expansion agrees with the identity exactly when no positive degree is detected. -/
theorem magFirstS_eq_length {g D : ℕ} (x : List (Fin g × Bool)) (hx : x.length ≤ D) :
    magFirstS g D (wordCode g D x) = x.length ↔ FreeGroup.mk x = 1 := by
  rw [magFirstS_code x hx]
  let d := firstIdx (fun i => degTest x (firstRow x) (i + 1) = true) x.length
  have hd : d ≤ x.length := firstIdx_le
  change d = x.length ↔ _
  rw [show d = x.length ↔ ¬d < x.length by omega]
  unfold d
  rw [firstIdx_lt_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨u, hu, hlen, hne⟩ := exists_magnus_coeff_ne_zero x hn
    have hpos := List.length_pos_iff.2 hu
    apply h
    refine ⟨u.length - 1, by omega, degTest_iff.2 ⟨u, by omega, ?_⟩⟩
    rwa [firstRow_dot, ← magnus_coeff_eq_wordCol]
  · intro h
    rintro ⟨i, -, hi⟩
    obtain ⟨u, hlen, hne⟩ := degTest_iff.1 hi
    have hn : u ≠ [] := fun hu => by simp [hu] at hlen
    rw [firstRow_dot, ← magnus_coeff_eq_wordCol, h, magnusSeries_one, NCSeries.coeff_one,
      ite_eq_right hn] at hne
    exact hne rfl

section Polytime
variable {W G D N M : List Bool → ℕ} {X R : List Bool → List Bool}

/-- Computing the first unit row is polynomial-time. -/
theorem magFirstRow_FP (hW : UnaryFn W) (hN : UnaryFn N) :
    (fun q => magFirstRow (W q) (N q)) ∈ FP :=
  flatMap_range_mem_FP' hN (WordFn.ite (FPPred.eq UnaryFn.idx (UnaryFn.const 0))
    (WordFn.const (hW.comp pairFst_mem_FP) 1) (WordFn.zero (hW.comp pairFst_mem_FP)))

/-- Testing a row against the basis at a specified degree is polynomial-time. -/
theorem magHasS_FP (hW : UnaryFn W) (hG : UnaryFn G) (hN : UnaryFn N)
    (hX : X ∈ FP) (hM : UnaryFn M) (hR : R ∈ FP) :
    FPPred fun q => magHasS (W q) (G q) (X q) (N q) (M q) (R q) = true := by
  have hb := magBasisS_FP hW hG hN hX hM
  have hk := magBasisSize_unary hN hb
  have hW' := hW.comp pairFst_mem_FP
  have hN' := hN.comp pairFst_mem_FP
  let p (q : List Bool) (j : ℕ) := magWordNZ (intDotS (W q) (N q) (R q)
    (magBasisAt (W q) (N q) (magBasisS (W q) (G q) (X q) (N q) (M q)) j)) = true
  have ht := UnaryFn.firstIdx_of_iff (p := p) hk (magWordNZ_FP
    (intDotS_FP hW' hN' (mem_FP_comp pairFst_mem_FP hR)
      (magBasisAt_FP hW' hN' (mem_FP_comp pairFst_mem_FP hb) UnaryFn.idx))) fun q j _ => by
    simp [p]
  exact (FPPred.lt ht hk).of_iff fun q => by simp [magHasS, p]

/-- Searching for the first nonzero positive degree is polynomial-time. -/
theorem magFirstS_unary (hG : UnaryFn G) (hD : UnaryFn D) (hX : X ∈ FP) :
    UnaryFn fun q => magFirstS (G q) (D q) (X q) := by
  have hl := wlenS_unary hG hD hX
  have hn := (hl.add (UnaryFn.const 1)).comp pairFst_mem_FP
  have hw := magWidth_unary hn
  refine UnaryFn.firstIdx_of_iff hl
    (magHasS_FP hw (hG.comp pairFst_mem_FP) hn (mem_FP_comp pairFst_mem_FP hX)
      (UnaryFn.idx.add (UnaryFn.const 1)) (magFirstRow_FP hw hn)) fun q i _ => ?_
  simp

end Polytime

end CanonFP
end Counting
