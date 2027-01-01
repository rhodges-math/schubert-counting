
module

public import SchubertCounting.Paper.CountingFixedJoinProductSolveCode

/-! # Zero-cost pencils and initial inverse-output windows -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- An affine coefficient table is indexed by coefficient, matrix row, and matrix column. -/
def affineCoefficientS (z C : List Bool) (s l i j : ℕ) : List Bool :=
  F.ent z C s (l * s + i) j

/-- An entry of a letter matrix of the product of the two joined tuples: the identity for the
constant letter, a first-list letter tensored with the identity, or the identity tensored with a
second-list letter. -/
def productLetterEntryS (z X Y : List Bool) (d : ProductJoinCodeShape)
    (x y l i j : ℕ) : List Bool :=
  let n := joinPointSizeS d.secondSize y
  if l = 0 then
    if i = j then F.one z else F.zero z
  else if l ≤ d.firstLetters then
    if i % n = j % n then
      joinTupleEntryS F z X d.firstSize d.firstLetters x d.firstAnchor l (i / n) (j / n)
    else F.zero z
  else if i / n = j / n then
    joinTupleEntryS F z Y d.secondSize d.secondLetters y d.secondAnchor (l - d.firstLetters)
      (i % n) (j % n)
  else F.zero z

/-- An entry of the affine pencil evaluated at the product of the two joined tuples. -/
def productPencilEntryS (z C X Y : List Bool) (d : ProductJoinCodeShape)
    (s x y i j : ℕ) : List Bool :=
  let n := joinPointSizeS d.firstSize x * joinPointSizeS d.secondSize y
  F.sumC z (fun l => F.mul z (affineCoefficientS F z C s l (i / n) (j / n))
    (productLetterEntryS F z X Y d x y l (i % n) (j % n))) (d.firstLetters + d.secondLetters + 1)

/-- The row-major code of an `s × s` square given entrywise. -/
def squareEntriesS (z : List Bool) (s : ℕ) (entry : ℕ → ℕ → List Bool) : List Bool :=
  (List.range (s * s)).flatMap fun t => fitTo (F.w z) (entry (t / s) (t % s))

/-- Evaluate the affine square at one product of constant points and zero costs. -/
def productZeroPencilS (z C X Y : List Bool) (d : ProductJoinCodeShape) (s x y : ℕ) : List Bool :=
  let n := joinPointSizeS d.firstSize x * joinPointSizeS d.secondSize y
  squareEntriesS F z (s * n) (productPencilEntryS F z C X Y d s x y)


/-- Test ordinary fullness of a square by eliminating its rows at zero costs. -/
def productZeroBaseFullS (z C X Y : List Bool) (d : ProductJoinCodeShape) (s : ℕ) : Bool :=
  let n := s * (d.firstSize * d.secondSize)
  let A := productZeroPencilS F z C X Y d s 0 0
  decide (F.rowStartS z (F.gjRunS z n n A) n n n = n)

/-- An entry of the affine coefficients bordered by the constant row `u` and column `v`. -/
def affineBorderEntryS (z C u v : List Bool) (s l i j : ℕ) : List Bool :=
  if i < s ∧ j < s then affineCoefficientS F z C s l i j
  else if l = 0 then
    if i < s then F.blk z v i
    else if j < s then F.blk z u j else F.zero z
  else F.zero z

/-- Add the constant row and column used to test whether one inverse output vanishes. -/
def productBorderCodeS (z C u v : List Bool) (d : ProductJoinCodeShape) (s : ℕ) : List Bool :=
  let n := s + 1
  (List.range ((d.firstLetters + d.secondLetters + 1) * n * n)).flatMap fun t =>
    fitTo (F.w z) (affineBorderEntryS F z C u v s (t / n / n) (t / n % n) (t % n))

/-- The column `v` repeated in each of the `n` diagonal copies. -/
def repeatProductColumnS (z v : List Bool) (s n : ℕ) : List Bool :=
  (List.range (s * n * n)).flatMap fun t =>
    fitTo (F.w z) (if t / n % n = t % n then F.blk z v (t / n / n) else F.zero z)

/-- The row `u` repeated in each of the `n` diagonal copies. -/
def repeatProductRowS (z u : List Bool) (s n : ℕ) : List Bool :=
  (List.range (n * (s * n))).flatMap fun t =>
    let c := t % (s * n)
    fitTo (F.w z) (if t / (s * n) = c % n then F.blk z u (c / n) else F.zero z)

/-- Solve for the repeated right-hand side and multiply by the repeated observation row. -/
def productZeroOutputS (z C X Y u v : List Bool) (d : ProductJoinCodeShape)
    (s x y : ℕ) : List Bool :=
  let n := joinPointSizeS d.firstSize x * joinPointSizeS d.secondSize y
  congruenceReadS F z (productZeroPencilS F z C X Y d s x y)
    (repeatProductColumnS F z v s n) (repeatProductRowS F z u s n)
    (s * n) (s * n) n n


section Complexity

variable {D : List Bool → ProductJoinCodeShape}
variable {Z C X Y U V : List Bool → List Bool} {S P Q L I J N : List Bool → ℕ}

/-- Reading an affine coefficient takes polynomial time. -/
theorem affineCoefficientS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hs : UnaryFn S)
    (hL : UnaryFn L) (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun q => affineCoefficientS F (Z q) (C q) (S q) (L q) (I q) (J q)) ∈ FP :=
  F.ent_FP hz hC hs ((hL.mul hs).add hi) hj

private theorem productLetterEntryS_FP (hz : Z ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hp : UnaryFn P) (hq : UnaryFn Q)
    (hL : UnaryFn L) (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun v => productLetterEntryS F (Z v) (X v) (Y v) (D v) (P v) (Q v) (L v) (I v)
        (J v)) ∈ FP := by
  have hn := joinPointSizeS_unary hd.secondSize hq
  have ha := hi.div hn
  have hb := hi.mod hn
  have hc := hj.div hn
  have ht := hj.mod hn
  have hz0 := F.zero_FP' hz
  have hz1 := F.one_FP' hz
  have h1 := joinTupleEntryS_FP F hz hx hd.firstSize hd.firstLetters hp hd.firstAnchor hL ha hc
  have h2 := joinTupleEntryS_FP F hz hy hd.secondSize hd.secondLetters hq hd.secondAnchor
    (hL.sub hd.firstLetters) hb ht
  exact FPPred.ite_mem_FP (FPPred.eq hL (UnaryFn.const 0))
    (FPPred.ite_mem_FP (FPPred.eq hi hj) hz1 hz0)
    (FPPred.ite_mem_FP (FPPred.le hL hd.firstLetters) (FPPred.ite_mem_FP (FPPred.eq hb ht) h1 hz0)
      (FPPred.ite_mem_FP (FPPred.eq ha hc) h2 hz0))

private theorem zeroShape_comp {D : List Bool → ProductJoinCodeShape} {f : List Bool → List Bool}
    (h : ProductJoinCodeShape.Unary D) (hf : f ∈ FP) : ProductJoinCodeShape.Unary (D ∘ f) :=
  ⟨h.firstLetters.comp hf, h.secondLetters.comp hf, h.firstSize.comp hf,
    h.secondSize.comp hf, h.firstAnchor.comp hf, h.secondAnchor.comp hf⟩


private theorem productPencilEntryS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hp : UnaryFn P) (hq : UnaryFn Q)
    (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun v => productPencilEntryS F (Z v) (C v) (X v) (Y v) (D v) (S v) (P v) (Q v) (I v)
        (J v)) ∈ FP := by
  have hn := (joinPointSizeS_unary hd.firstSize hp).mul (joinPointSizeS_unary hd.secondSize hq)
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hA' := affineCoefficientS_FP F hZ' (mem_FP_comp pairFst_mem_FP hC)
    hs.lift UnaryFn.idx (hi.div hn).lift (hj.div hn).lift
  have hT' := productLetterEntryS_FP F hZ' (mem_FP_comp pairFst_mem_FP hx)
      (mem_FP_comp pairFst_mem_FP hy)
    (zeroShape_comp hd pairFst_mem_FP) hp.lift hq.lift UnaryFn.idx (hi.mod hn).lift (hj.mod hn).lift
  exact F.sumC_FP hz ((hd.firstLetters.add hd.secondLetters).add (UnaryFn.const 1))
    (F.mul_FP hZ' hA' hT')

/-- Evaluating the affine square at zero costs takes polynomial time. -/
theorem productZeroPencilS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) (hp : UnaryFn P) (hq : UnaryFn Q) :
    (fun q => productZeroPencilS F (Z q) (C q) (X q) (Y q) (D q) (S q) (P q) (Q q)) ∈ FP := by
  have hn := (joinPointSizeS_unary hd.firstSize hp).mul (joinPointSizeS_unary hd.secondSize hq)
  have hM := hs.mul hn
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hEntry := productPencilEntryS_FP F hZ' (mem_FP_comp pairFst_mem_FP hC)
    (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hy)
        (zeroShape_comp hd pairFst_mem_FP)
    hs.lift hp.lift hq.lift (UnaryFn.idx.div hM.lift) (UnaryFn.idx.mod hM.lift)
  exact flatMap_range_mem_FP' (hM.mul hM) (fitTo_mem_FP (F.w_unary.comp hZ') hEntry)

private theorem productZeroPencilS_length (z C X Y : List Bool)
    (d : ProductJoinCodeShape) (s x y : ℕ) :
    let m := s * (joinPointSizeS d.firstSize x * joinPointSizeS d.secondSize y)
    (productZeroPencilS F z C X Y d s x y).length = m * m * F.w z := by
  unfold productZeroPencilS squareEntriesS
  exact length_flatMap_range_const _ _ _ (fun _ => length_fitTo _ _)

/-- The fullness test at zero costs is a polynomial-time predicate. -/
theorem productZeroBaseFullS_pred (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) :
    FPPred fun q => productZeroBaseFullS F (Z q) (C q) (X q) (Y q) (D q) (S q) = true := by
  have h0 := UnaryFn.const 0
  have hn := hs.mul (hd.firstSize.mul hd.secondSize)
  have hA := productZeroPencilS_FP F hz hC hx hy hd hs h0 h0
  have hRun := F.gjRunS_FP hz hA hn hn fun q => productZeroPencilS_length F _ _ _ _ _ _ 0 0
  exact (FPPred.eq (F.rowStartS_unary hz hRun hn hn hn) hn).of_iff fun q => by
    simp only [productZeroBaseFullS, decide_eq_true_eq]


private theorem affineBorderEntryS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hu : U ∈ FP) (hv : V ∈ FP)
    (hs : UnaryFn S) (hL : UnaryFn L) (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun q => affineBorderEntryS F (Z q) (C q) (U q) (V q) (S q) (L q) (I q) (J q)) ∈ FP := by
  have hI := FPPred.lt hi hs
  have hJ := FPPred.lt hj hs
  have h0 := F.zero_FP' hz
  exact FPPred.ite_mem_FP (hI.and hJ) (affineCoefficientS_FP F hz hC hs hL hi hj)
    (FPPred.ite_mem_FP (FPPred.eq hL (UnaryFn.const 0))
      (FPPred.ite_mem_FP hI (F.blk_FP hz hv hi) (FPPred.ite_mem_FP hJ (F.blk_FP hz hu hj) h0)) h0)

/-- Bordering the affine coefficients takes polynomial time. -/
theorem productBorderCodeS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hu : U ∈ FP) (hv : V ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hs : UnaryFn S) :
    (fun q => productBorderCodeS F (Z q) (C q) (U q) (V q) (D q) (S q)) ∈ FP := by
  have hn := hs.add (UnaryFn.const 1)
  have hL := (hd.firstLetters.add hd.secondLetters).add (UnaryFn.const 1)
  have ht := UnaryFn.idx.div hn.lift
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hEntry := affineBorderEntryS_FP F hZ' (mem_FP_comp pairFst_mem_FP hC)
    (mem_FP_comp pairFst_mem_FP hu) (mem_FP_comp pairFst_mem_FP hv) hs.lift
    (ht.div hn.lift) (ht.mod hn.lift) (UnaryFn.idx.mod hn.lift)
  exact flatMap_range_mem_FP' ((hL.mul hn).mul hn) (fitTo_mem_FP (F.w_unary.comp hZ') hEntry)


private theorem repeatProductColumnS_FP (hz : Z ∈ FP) (hv : V ∈ FP) (hs : UnaryFn S)
    (hn : UnaryFn N) :
    (fun q => repeatProductColumnS F (Z q) (V q) (S q) (N q)) ∈ FP := by
  have ht := UnaryFn.idx.div hn.lift
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hV' := mem_FP_comp pairFst_mem_FP hv
  exact flatMap_range_mem_FP' ((hs.mul hn).mul hn) (fitTo_mem_FP (F.w_unary.comp hZ')
    (FPPred.ite_mem_FP (FPPred.eq (ht.mod hn.lift) (UnaryFn.idx.mod hn.lift))
      (F.blk_FP hZ' hV' (ht.div hn.lift)) (F.zero_FP' hZ')))

private theorem repeatProductRowS_FP (hz : Z ∈ FP) (hu : U ∈ FP) (hs : UnaryFn S) (hn : UnaryFn N) :
    (fun q => repeatProductRowS F (Z q) (U q) (S q) (N q)) ∈ FP := by
  have hc := (hs.mul hn).lift
  have ht := UnaryFn.idx.mod hc
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hU' := mem_FP_comp pairFst_mem_FP hu
  exact flatMap_range_mem_FP' (hn.mul (hs.mul hn)) (fitTo_mem_FP (F.w_unary.comp hZ')
    (FPPred.ite_mem_FP (FPPred.eq (UnaryFn.idx.div hc) (ht.mod hn.lift))
      (F.blk_FP hZ' hU' (ht.div hn.lift)) (F.zero_FP' hZ')))

/-- The inverse output at zero costs takes polynomial time. -/
theorem productZeroOutputS_FP (hz : Z ∈ FP) (hC : C ∈ FP) (hx : X ∈ FP) (hy : Y ∈ FP)
    (hu : U ∈ FP) (hv : V ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hs : UnaryFn S) (hp : UnaryFn P) (hq : UnaryFn Q) :
    (fun q => productZeroOutputS F (Z q) (C q) (X q) (Y q) (U q) (V q) (D q) (S q) (P q)
        (Q q)) ∈ FP := by
  have hn := (joinPointSizeS_unary hd.firstSize hp).mul (joinPointSizeS_unary hd.secondSize hq)
  exact congruenceReadS_FP hz (productZeroPencilS_FP F hz hC hx hy hd hs hp hq)
    (repeatProductColumnS_FP F hz hv hs hn) (repeatProductRowS_FP F hz hu hs hn) (hs.mul hn)
        (hs.mul hn) hn hn

end Complexity

end Counting.FixedJoin
