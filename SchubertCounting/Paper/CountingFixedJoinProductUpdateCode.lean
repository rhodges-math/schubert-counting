
module

public import SchubertCounting.Paper.CountingFixedJoinProductSolveCode

/-! # Repacking the updated product coefficient tables -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

variable (F : FieldCode)

/-- Write one product window, with zeros in the padded rows and columns. -/
def writeProductPointS (z : List Bool) (d : ProductJoinCodeShape) (x y N : ℕ)
    (entry : ℕ → ℕ → ℕ → ℕ → ℕ → List Bool) : List Bool :=
  let r := d.capacity
  let m := joinPointSizeS d.firstSize x
  let n := joinPointSizeS d.secondSize y
  ((List.range ((r * N) * r)).flatMap fun v =>
    let a := v / r / N
    let t := v / r % N
    let c := v % r
    fitTo (F.w z) (if a < m * n ∧ c < m * n then entry (a / n) (a % n) t (c / n) (c % n)
      else F.zero z))

/-- Write each point in increasing first-point, second-point order. -/
def writeProductPointsS (z : List Bool) (d : ProductJoinCodeShape) (N : ℕ)
    (point : ℕ → ℕ → List Bool) : List Bool :=
  let p := d.secondLetters + 2
  (List.range d.points).flatMap fun t =>
    fitTo (coeffTableWidth F z d.capacity d.capacity N) (point (t / p) (t % p))

/-- Repack the first-list blocked solution at one product point. -/
def firstProductPointS (z S X bits : List Bool) (d : ProductJoinCodeShape) (x y N b : ℕ) :
    List Bool :=
  let n := joinPointSizeS d.secondSize y
  let m := joinPointSizeS d.firstSize x
  let W := firstProductJoinReadS F z S X bits d x y N b
  writeProductPointS F z d x y N fun i a t j c =>
      F.ent z W (m * n) ((i * N + t) * n + a) (j * n + c)


/-- Store the separate second-list solutions for all selected first-factor entries. -/
def secondProductPointSolutionsS (z S Y bits : List Bool) (d : ProductJoinCodeShape)
    (x y N b : ℕ) : List Bool :=
  let m := joinPointSizeS d.firstSize x
  let n := joinPointSizeS d.secondSize y
  let C := coeffTableWidth F z n n N
  (List.range (m * m)).flatMap fun t =>
    fitTo C (secondProductJoinReadS F z S Y bits d x y N b (t / m) (t % m))

/-- Repack the second-list solutions at one product point. -/
def secondProductPointS (z S Y bits : List Bool) (d : ProductJoinCodeShape) (x y N b : ℕ) :
    List Bool :=
  let m := joinPointSizeS d.firstSize x
  let n := joinPointSizeS d.secondSize y
  let W := secondProductPointSolutionsS F z S Y bits d x y N b
  writeProductPointS F z d x y N fun i a t j c =>
    F.ent z (coeffTableSlotS F z W n n N (i * m + j)) n (a * N + t) c

/-- Update all product windows for the first list of letters. -/
def firstProductUpdateS (z S X bits : List Bool) (d : ProductJoinCodeShape) (N b : ℕ) : List Bool :=
  writeProductPointsS F z d N fun x y => firstProductPointS F z S X bits d x y N b

/-- Update all product windows for the second list of letters. -/
def secondProductUpdateS (z S Y bits : List Bool) (d : ProductJoinCodeShape)
    (N b : ℕ) : List Bool :=
  writeProductPointsS F z d N fun x y => secondProductPointS F z S Y bits d x y N b


section Complexity

variable {Z S X Y Bits : List Bool → List Bool} {D : List Bool → ProductJoinCodeShape}
variable {P Q N B : List Bool → ℕ}

private theorem productCapacity_unary (hd : ProductJoinCodeShape.Unary D) :
    UnaryFn fun q => (D q).capacity :=
  (hd.firstSize.add hd.firstSize).mul (hd.secondSize.add hd.secondSize)

/-- The padded point writer has polynomial running time when its in-range entry reader does. -/
theorem writeProductPointS_FP {entry : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → List Bool}
    (hz : Z ∈ FP) (hd : ProductJoinCodeShape.Unary D)
    (hp : UnaryFn P) (hq : UnaryFn Q) (hN : UnaryFn N)
    (he : (fun v =>
      let q := pairFst v
      let r := (D q).capacity
      let a := (pairSnd v).length / r / N q
      let t := (pairSnd v).length / r % N q
      let c := (pairSnd v).length % r
      let n := joinPointSizeS (D q).secondSize (Q q)
      entry q (a / n) (a % n) t (c / n) (c % n)) ∈ FP) :
    (fun v => writeProductPointS F (Z v) (D v) (P v) (Q v) (N v) (entry v)) ∈ FP := by
  have r := productCapacity_unary hd
  have m := joinPointSizeS_unary hd.firstSize hp
  have n := joinPointSizeS_unary hd.secondSize hq
  have a := (UnaryFn.idx.div r.lift).div hN.lift
  have c := UnaryFn.idx.mod r.lift
  have hs := (m.mul n).lift
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  exact flatMap_range_mem_FP' ((r.mul hN).mul r)
    (fitTo_mem_FP (F.w_unary.comp hZ')
      (FPPred.ite_mem_FP ((FPPred.lt a hs).and (FPPred.lt c hs)) he (F.zero_FP' hZ')))


/-- Packing the grid costs polynomial time when each point window can be written in polynomial time.
-/
theorem writeProductPointsS_FP {point : List Bool → ℕ → ℕ → List Bool}
    (hz : Z ∈ FP) (hd : ProductJoinCodeShape.Unary D) (hN : UnaryFn N)
    (hp : (fun q =>
      let v := pairFst q
      let p := (D v).secondLetters + 2
      point v ((pairSnd q).length / p) ((pairSnd q).length % p)) ∈ FP) :
    (fun q => writeProductPointsS F (Z q) (D q) (N q) (point q)) ∈ FP := by
  have h2 := UnaryFn.const 2
  have hP := (hd.firstLetters.add h2).mul (hd.secondLetters.add h2)
  have hR := productCapacity_unary hd
  have hW := (((hR.mul hN).mul hR).mul (F.w_unary.comp hz)).lift
  exact flatMap_range_mem_FP' hP (fitTo_mem_FP hW hp)


private theorem productShape_lift {D : List Bool → ProductJoinCodeShape}
    (h : ProductJoinCodeShape.Unary D) : ProductJoinCodeShape.Unary fun q => D (pairFst q) :=
  ⟨h.firstLetters.lift, h.secondLetters.lift, h.firstSize.lift, h.secondSize.lift,
    h.firstAnchor.lift, h.secondAnchor.lift⟩

private theorem firstProductPointS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hx : X ∈ FP) (hBits : Bits ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hp : UnaryFn P) (hq : UnaryFn Q) (hN : UnaryFn N)
    (hb : UnaryFn B) :
    (fun v => firstProductPointS F (Z v) (S v) (X v) (Bits v) (D v) (P v) (Q v) (N v)
        (B v)) ∈ FP := by
  have hr := (productCapacity_unary hd).lift
  have hm := (joinPointSizeS_unary hd.firstSize hp).lift
  have hn := (joinPointSizeS_unary hd.secondSize hq).lift
  have ha := (UnaryFn.idx.div hr).div hN.lift
  have ht := (UnaryFn.idx.div hr).mod hN.lift
  have hc := UnaryFn.idx.mod hr
  have hW := mem_FP_comp pairFst_mem_FP (firstProductJoinReadS_FP F hz hs hx hBits hd hp hq hN hb)
  refine writeProductPointS_FP F (entry := fun v i a t j c =>
    let n := joinPointSizeS (D v).secondSize (Q v)
    let m := joinPointSizeS (D v).firstSize (P v)
    let W := firstProductJoinReadS F (Z v) (S v) (X v) (Bits v) (D v) (P v) (Q v) (N v) (B v)
    F.ent (Z v) W (m * n) ((i * N v + t) * n + a) (j * n + c)) hz hd hp hq hN ?_
  exact F.ent_FP (mem_FP_comp pairFst_mem_FP hz) hW (hm.mul hn)
    (((((ha.div hn).mul hN.lift).add ht).mul hn).add (ha.mod hn))
    (((hc.div hn).mul hn).add (hc.mod hn))


private theorem secondProductPointSolutionsS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hy : Y ∈ FP)
    (hBits : Bits ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hp : UnaryFn P) (hq : UnaryFn Q) (hN : UnaryFn N)
    (hb : UnaryFn B) :
    (fun v => secondProductPointSolutionsS F (Z v) (S v) (Y v) (Bits v) (D v)
      (P v) (Q v) (N v) (B v)) ∈ FP := by
  have hm := joinPointSizeS_unary hd.firstSize hp
  have hn := joinPointSizeS_unary hd.secondSize hq
  have hC := (((hn.mul hN).mul hn).mul (F.w_unary.comp hz)).lift
  have hW := secondProductJoinReadS_FP F (mem_FP_comp pairFst_mem_FP hz)
    (mem_FP_comp pairFst_mem_FP hs) (mem_FP_comp pairFst_mem_FP hy)
        (mem_FP_comp pairFst_mem_FP hBits)
    (productShape_lift hd) hp.lift hq.lift hN.lift hb.lift (UnaryFn.idx.div hm.lift)
        (UnaryFn.idx.mod hm.lift)
  exact flatMap_range_mem_FP' (hm.mul hm) (fitTo_mem_FP hC hW)

private theorem secondProductPointS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hy : Y ∈ FP) (hBits : Bits ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hp : UnaryFn P) (hq : UnaryFn Q) (hN : UnaryFn N)
    (hb : UnaryFn B) :
    (fun v => secondProductPointS F (Z v) (S v) (Y v) (Bits v) (D v) (P v) (Q v) (N v)
        (B v)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hz
  have hSol := mem_FP_comp pairFst_mem_FP
      (secondProductPointSolutionsS_FP F hz hs hy hBits hd hp hq hN hb)
  have hr := (productCapacity_unary hd).lift
  have hm := (joinPointSizeS_unary hd.firstSize hp).lift
  have hn := (joinPointSizeS_unary hd.secondSize hq).lift
  have ha := (UnaryFn.idx.div hr).div hN.lift
  have ht := (UnaryFn.idx.div hr).mod hN.lift
  have hc := UnaryFn.idx.mod hr
  have hSlot := coeffTableSlotS_FP F hZ' hSol hn hn hN.lift (((ha.div hn).mul hm).add (hc.div hn))
  refine writeProductPointS_FP F (entry := fun v i a t j c =>
    let m := joinPointSizeS (D v).firstSize (P v)
    let n := joinPointSizeS (D v).secondSize (Q v)
    let W := secondProductPointSolutionsS F (Z v) (S v) (Y v) (Bits v) (D v) (P v) (Q v) (N v) (B v)
    F.ent (Z v) (coeffTableSlotS F (Z v) W n n (N v) (i * m + j)) n (a * N v + t) c)
        hz hd hp hq hN ?_
  exact F.ent_FP hZ' hSlot hn (((ha.mod hn).mul hN.lift).add ht) (hc.mod hn)


/-- The update by the first list takes polynomial time. -/
theorem firstProductUpdateS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hx : X ∈ FP) (hBits : Bits ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hN : UnaryFn N) (hb : UnaryFn B) :
    (fun v => firstProductUpdateS F (Z v) (S v) (X v) (Bits v) (D v) (N v) (B v)) ∈ FP := by
  have hP := (hd.secondLetters.add (UnaryFn.const 2)).lift
  exact writeProductPointsS_FP F hz hd hN
    (firstProductPointS_FP F (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP hs)
      (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hBits) (productShape_lift hd)
      (UnaryFn.idx.div hP) (UnaryFn.idx.mod hP) hN.lift hb.lift)

/-- The update by the second list takes polynomial time. -/
theorem secondProductUpdateS_FP (hz : Z ∈ FP) (hs : S ∈ FP) (hy : Y ∈ FP) (hBits : Bits ∈ FP)
    (hd : ProductJoinCodeShape.Unary D) (hN : UnaryFn N) (hb : UnaryFn B) :
    (fun v => secondProductUpdateS F (Z v) (S v) (Y v) (Bits v) (D v) (N v) (B v)) ∈ FP := by
  have hP := (hd.secondLetters.add (UnaryFn.const 2)).lift
  exact writeProductPointsS_FP F hz hd hN
    (secondProductPointS_FP F (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP hs)
      (mem_FP_comp pairFst_mem_FP hy) (mem_FP_comp pairFst_mem_FP hBits) (productShape_lift hd)
      (UnaryFn.idx.div hP) (UnaryFn.idx.mod hP) hN.lift hb.lift)

end Complexity

end Counting.FixedJoin
