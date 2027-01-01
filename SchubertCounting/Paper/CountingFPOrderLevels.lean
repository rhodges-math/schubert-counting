module

public import SchubertCounting.Paper.CountingFPOrderWeight
public import SchubertCounting.Paper.CountingFPSkewElimSpec
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith

/-!
# Start, transition and terminal coefficients at each level

Each coefficient in the leveled system is read from the canonical form. Comparing the
primary values and the level indices determines whether it contributes.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields Matrix FPLinearAlgebra LinearProgramming Complexity CanonFP

variable (F : FieldCode) (z : List Bool)

/-- The start coefficient at the given level, on codes. -/
def layerStartS (W g D : ℕ) (A X : List Bool) (i s : ℕ) : List Bool :=
  if magWordNZ (wadd (canonWeightS W g D A X i) (word W s)) then F.zero z
  else entAt F z X (startOff g D) i

/-- The negated terminal coefficient at the given level and output, on codes. -/
def layerTermS (W g D : ℕ) (A X M : List Bool) (i s d : ℕ) : List Bool :=
  let off := wadd (word W s) (wsub (canonWeightS W g D A X i) M)
  if magWordNZ (wsub (word W d) off) then F.zero z
  else F.negC z (entAt F z X (termOff F z g D) i)

/-- The transition coefficient of the signed pencil at the two levels, on codes. -/
def layerTransS (W g D : ℕ) (A X : List Bool) (l i j s t : ℕ) : List Bool :=
  let c := wsub (wadd (canonWeightS W g D A X i) (letterWeightS W A l)) (canonWeightS W g D A X j)
  if magWordNZ (wsub c (wsub (word W t) (word W s))) then F.zero z
  else F.negC z (entAt F z X (transOff F z g D) (l * (D * D) + (i * D + j)))

variable {F z} {W g D L : ℕ} (a : Fin g → ℤ) (X : CanonData (Fin g × Bool) (F.K z))
  (hX : X.dim ≤ D) (hw : ∀ i, (X.words i).length ≤ D) (m : ℤ)

include hX hw in
/-- The start coefficient is read at the level of its start loss. -/
theorem layerStartS_eq (i : Fin X.dim) (s : Fin (L + 1))
    (hfit : Fits W (wordPot a X.words i + (s.val : ℤ))) :
    layerStartS F z W g D (vecStr W (padVec a) g) (canonCode F z g D X) i s =
      F.enc z ((layerSys a X.words X.rep.start X.rep.term X.rep.trans m L).C () (i, s)) := by
  rw [layerStartS, canonWeightS_code a X hX i (hw i), wadd_word,
    entAt_start X hX (i.2.trans_le hX), padVec, dite_eq_left i.2]
  have ht : magWordNZ (word W (wordPot a X.words i + (s.val : ℤ))) = true ↔
      (s.val : ℤ) ≠ -wordPot a X.words i := by
    rw [magWordNZ_word hfit]
    omega
  simp only [layerSys]
  by_cases hs : (s.val : ℤ) = -wordPot a X.words i
  · rw [ite_eq_right (fun he => ht.1 he hs), ite_eq_left hs]
  · rw [ite_eq_left (ht.2 hs), ite_eq_right hs, F.zero_eq]

include hX hw in
/-- The terminal coefficient is read at the level given by its distance from the output. -/
theorem layerTermS_eq (i : Fin X.dim) (s d : Fin (L + 1))
    (hfit : Fits W ((d.val : ℤ) - ((s.val : ℤ) + (wordPot a X.words i - m)))) :
    layerTermS F z W g D (vecStr W (padVec a) g) (canonCode F z g D X) (word W m) i s d =
      F.enc z (-((layerSys a X.words X.rep.start X.rep.term X.rep.trans m L).B (i, s) d)) := by
  rw [layerTermS]
  dsimp only
  rw [canonWeightS_code a X hX i (hw i), wsub_word, wadd_word, wsub_word,
    entAt_term X hX (i.2.trans_le hX), padVec, dite_eq_left i.2, F.negC_enc]
  have ht : magWordNZ (word W ((d.val : ℤ) - ((s.val : ℤ) + (wordPot a X.words i - m)))) = true ↔
      (d.val : ℤ) ≠ (s.val : ℤ) + (wordPot a X.words i - m) := by
    rw [magWordNZ_word hfit, sub_ne_zero]
  simp only [layerSys]
  by_cases hs : (d.val : ℤ) = (s.val : ℤ) + (wordPot a X.words i - m)
  · rw [ite_eq_right (fun he => ht.1 he hs), ite_eq_left hs]
  · rw [ite_eq_left (ht.2 hs), ite_eq_right hs, neg_zero, F.zero_eq]

include hX hw in
/-- A transition from level `s` to level `t` contributes when its loss is `t - s`. -/
theorem layerTransS_eq (l : Fin g × Bool) (i j : Fin X.dim) (s t : Fin (L + 1))
    (hfit : Fits W (loss a (wordPot a X.words) i l j - ((t.val : ℤ) - s.val))) :
    layerTransS F z W g D (vecStr W (padVec a) g) (canonCode F z g D X) (letIdx l) i j s t =
      F.enc z ((layerSys a X.words X.rep.start X.rep.term X.rep.trans m L).Qℓ l (i, s) (j, t)) := by
  have hi := i.2.trans_le hX
  have hj := j.2.trans_le hX
  have hl := letIdx_lt l
  have huv := mk_lt_mul hl (mk_lt_mul hi hj)
  have hread := entAt_trans X hX huv
  obtain ⟨h₁, h₂, h₃⟩ := flat_div_mod (l := letIdx l) hi hj
  rw [h₁, h₂, h₃, padTrans, dite_eq_left hl, letOf_letIdx, padMat, dite_eq_left ⟨i.2, j.2⟩]
    at hread
  simp only [Fin.eta] at hread
  rw [layerTransS]
  dsimp only
  rw [canonWeightS_code a X hX i (hw i), canonWeightS_code a X hX j (hw j),
    letterWeightS_code a hl, letOf_letIdx, wadd_word, wsub_word, wsub_word, wsub_word, hread,
    F.negC_enc]
  have ht : magWordNZ (word W (loss a (wordPot a X.words) i l j - ((t.val : ℤ) - s.val))) =
      true ↔ loss a (wordPot a X.words) i l j ≠ (t.val : ℤ) - s.val := by
    rw [magWordNZ_word hfit, sub_ne_zero]
  simp only [layerSys, Matrix.neg_apply, levTrans]
  unfold loss at ht
  by_cases he : loss a (wordPot a X.words) i l j = (t.val : ℤ) - s.val
  · rw [ite_eq_right (fun h => ht.1 h he), ite_eq_left he]
  · rw [ite_eq_left (ht.2 he), ite_eq_right he, neg_zero, F.zero_eq]

section Complexity

variable (F) {Z A X M : List Bool → List Bool} {W G D I J S T Ld : List Bool → ℕ}

/-- Reading a start coefficient of the leveled system is polynomial-time. -/
theorem layerStartS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP)
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D) (hI : UnaryFn I) (hS : UnaryFn S) :
    (fun q => layerStartS F (Z q) (W q) (G q) (D q) (A q) (X q) (I q) (S q)) ∈ FP := by
  have htest := wadd_mem_FP (canonWeightS_FP hW hG hD hI hA hX) (WordFn.ofNat hW hS)
  exact FPPred.ite_mem_FP (magWordNZ_FP htest) (F.zero_FP' hZ)
    (entAt_FP hZ hX (startOff_unary hG hD) hI)

/-- Reading a terminal coefficient of the leveled system is polynomial-time. -/
theorem layerTermS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP) (hM : M ∈ FP)
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D)
    (hI : UnaryFn I) (hS : UnaryFn S) (hT : UnaryFn T) :
    (fun q => layerTermS F (Z q) (W q) (G q) (D q) (A q) (X q) (M q) (I q) (S q) (T q)) ∈ FP := by
  have htest := wsub_mem_FP (WordFn.ofNat hW hT) (wadd_mem_FP (WordFn.ofNat hW hS)
    (wsub_mem_FP (canonWeightS_FP hW hG hD hI hA hX) hM))
  exact FPPred.ite_mem_FP (magWordNZ_FP htest) (F.zero_FP' hZ)
    (F.negC_FP hZ (entAt_FP hZ hX (termOff_unary hZ hG hD) hI))

/-- Reading a transition coefficient of the leveled system is polynomial-time. -/
theorem layerTransS_FP (hZ : Z ∈ FP) (hA : A ∈ FP) (hX : X ∈ FP) (hW : UnaryFn W)
    (hG : UnaryFn G) (hD : UnaryFn D) (hL : UnaryFn Ld) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hS : UnaryFn S) (hT : UnaryFn T) :
    (fun q => layerTransS F (Z q) (W q) (G q) (D q) (A q) (X q) (Ld q) (I q) (J q) (S q) (T q))
      ∈ FP := by
  have hloss := wsub_mem_FP (wadd_mem_FP (canonWeightS_FP hW hG hD hI hA hX)
    (letterWeightS_FP hW hL hA)) (canonWeightS_FP hW hG hD hJ hA hX)
  have htest := wsub_mem_FP hloss (wsub_mem_FP (WordFn.ofNat hW hT) (WordFn.ofNat hW hS))
  exact FPPred.ite_mem_FP (magWordNZ_FP htest) (F.zero_FP' hZ)
    (F.negC_FP hZ (entAt_FP hZ hX (transOff_unary hZ hG hD)
      ((hL.mul (hD.mul hD)).add ((hI.mul hD).add hJ))))

end Complexity

end SkewFP

end Counting
