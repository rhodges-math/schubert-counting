module

public import SchubertCounting.Paper.CountingFixedJoinPrecision
public import SchubertCounting.Paper.CountingJoinCongruenceMatrixCode
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP

/-! # Coefficient-window scanning and reindexing on field codes -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity LinearProgramming FPLinearAlgebra Matrix

variable (F : FieldCode)

/-- Test the degree slice of a row-major coefficient window for zero. -/
def coeffSliceZeroS (z X : List Bool) (m n N d : ℕ) : Bool :=
  decide (∀ t < m * n, F.isZero z (F.ent z X n ((t / n) * N + d) (t % n)) = true)

/-- The first nonzero degree, returning the precision when every coefficient is zero. -/
def coeffWindowLeadS (z X : List Bool) (m n N : ℕ) : ℕ :=
  firstIdx (fun d => coeffSliceZeroS F z X m n N d = false) N

private theorem coeffSliceZeroS_pred {Z X : List Bool → List Bool} {m n N d : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N) (hd : UnaryFn d) :
    FPPred fun q => coeffSliceZeroS F (Z q) (X q) (m q) (n q) (N q) (d q) = true := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hi := ((UnaryFn.idx.div hn.lift).mul hN.lift).add hd.lift
  have hj := UnaryFn.idx.mod hn.lift
  exact (fpPred_forall_bool
    (g := fun q t => F.isZero (Z q) (F.ent (Z q) (X q) (n q) ((t / n q) * N q + d q) (t % n q)))
    (hm.mul hn) (F.isZero_FP hZ' (F.ent_FP hZ' hX' hn.lift hi hj))).of_iff
      (fun q => by simp only [coeffSliceZeroS, decide_eq_true_eq])

/-- Finding the first nonzero coefficient requires polynomial time in the field code and window
size. -/
theorem coeffWindowLeadS_unary {Z X : List Bool → List Bool} {m n N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N) :
    UnaryFn fun q => coeffWindowLeadS F (Z q) (X q) (m q) (n q) (N q) := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have h := (coeffSliceZeroS_pred F hZ' hX' hm.lift hn.lift hN.lift UnaryFn.idx).not
  refine UnaryFn.firstIdx_of_iff hN
    (p := fun q d => coeffSliceZeroS F (Z q) (X q) (m q) (n q) (N q) d = false)
    (r := fun y => coeffSliceZeroS F (Z (pairFst y)) (X (pairFst y))
      (m (pairFst y)) (n (pairFst y)) (N (pairFst y)) (pairSnd y).length = false)
    (h.of_iff fun _ => by simp) ?_
  intro q d hd
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

variable {z : List Bool} {m n N : ℕ}

/-- Encode row and degree as one row index in the finite congruence format. -/
def coeffWindowCode (S : Matrix (Fin m × Fin N) (Fin n) (F.K z)) : List Bool :=
  congruenceMatrixCode (F := F) (z := z) finProdFinEquiv.symm (Equiv.refl _) S

/-- Read an encoded row and degree at their row-major address. -/
theorem coeffWindowCode_entry (S : Matrix (Fin m × Fin N) (Fin n) (F.K z))
    (i : Fin m) (d : Fin N) (j : Fin n) :
    F.ent z (coeffWindowCode F S) n (i.val * N + d.val) j.val = F.enc z (S (i, d) j) := by
  let t : Fin (m * N) := finProdFinEquiv (i, d)
  have ht : t.val = i.val * N + d.val := by
    change d.val + N * i.val = _
    ac_rfl
  rw [← ht]
  unfold coeffWindowCode congruenceMatrixCode
  rw [FieldCode.ent_matEnc t.isLt j.isLt]
  simp only [CanonFP.padRect, dite_eq_left (And.intro t.isLt j.isLt), Matrix.submatrix_apply,
    Equiv.refl_apply]
  rw [show finProdFinEquiv.symm t = (i, d) from finProdFinEquiv.symm_apply_apply (i, d)]

/-- The slice test on codes holds exactly when the slice at `d` vanishes. -/
theorem coeffSliceZeroS_enc (S : Matrix (Fin m × Fin N) (Fin n) (F.K z)) (d : Fin N) :
    coeffSliceZeroS F z (coeffWindowCode F S) m n N d.val = true ↔
      ∀ i j, S (i, d) j = 0 := by
  rw [coeffSliceZeroS, decide_eq_true_eq]
  constructor
  · intro h i j
    let t : Fin (m * n) := finProdFinEquiv (i, j)
    have hi : t.val / n = i.val :=
      congrArg (fun x : Fin m × Fin n => x.1.val) (finProdFinEquiv.symm_apply_apply (i, j))
    have hj : t.val % n = j.val :=
      congrArg (fun x : Fin m × Fin n => x.2.val) (finProdFinEquiv.symm_apply_apply (i, j))
    have ht := h t.val t.isLt
    rw [hi, hj, coeffWindowCode_entry F S i d j, F.isZero_enc_iff] at ht
    exact ht
  · intro h t ht
    let ij : Fin m × Fin n := finProdFinEquiv.symm ⟨t, ht⟩
    change F.isZero z (F.ent z (coeffWindowCode F S) n (ij.1.val * N + d.val) ij.2.val) = true
    rw [coeffWindowCode_entry F S ij.1 d ij.2, F.isZero_enc_iff]
    exact h ij.1 ij.2

/-- The encoded scan returns the same finite order as the mathematical window scan. -/
theorem coeffWindowLeadS_enc (S : Matrix (Fin m × Fin N) (Fin n) (F.K z)) (d : Fin N)
    (hfirst : ∃ i j, S (i, d) j ≠ 0)
    (hzero : ∀ (e : Fin N), e < d → ∀ i j, S (i, e) j = 0) :
    coeffWindowLeadS F z (coeffWindowCode F S) m n N = d.val := by
  apply firstIdx_eq_of d.isLt.le
  · intro e he
    have hN : e < N := he.trans d.isLt
    have hz := (coeffSliceZeroS_enc F S ⟨e, hN⟩).mpr (hzero ⟨e, hN⟩ he)
    simp [hz]
  · intro _
    obtain ⟨i, j, hij⟩ := hfirst
    have hn : ¬ coeffSliceZeroS F z (coeffWindowCode F S) m n N d.val = true :=
      fun h => hij ((coeffSliceZeroS_enc F S d).mp h i j)
    simpa using hn


/-- Reindex the degrees of a coded coefficient window: degree `e` of each row block is
degree `pick e` of the input window when `keep e` holds and `pick e < N`, and zero otherwise. -/
def reindexCoeffWindowS (z X : List Bool) (m n N M : ℕ)
    (pick : ℕ → ℕ) (keep : ℕ → Prop) [DecidablePred keep] : List Bool :=
  (List.range ((m * M) * n)).flatMap fun t =>
    let e := (t / n) % M
    if keep e ∧ pick e < N then
      F.ent z X n ((t / n / M) * N + pick e) (t % n)
    else F.zero z

private theorem reindexCoeffWindowS_FP {Z X : List Bool → List Bool}
    {rows cols N M : List Bool → ℕ} {pick : List Bool → ℕ → ℕ}
    {keep : List Bool → ℕ → Prop} [∀ q, DecidablePred (keep q)]
    (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hr : UnaryFn rows) (hc : UnaryFn cols) (hN : UnaryFn N) (hM : UnaryFn M)
    (hp : UnaryFn fun q => pick (pairFst q) ((pairSnd q).length / cols (pairFst q) % M (pairFst q)))
    (hk : FPPred fun q =>
        keep (pairFst q) ((pairSnd q).length / cols (pairFst q) % M (pairFst q))) :
    (fun q => reindexCoeffWindowS F (Z q) (X q) (rows q) (cols q)
      (N q) (M q) (pick q) (keep q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hx := mem_FP_comp pairFst_mem_FP hX
  have ht := UnaryFn.idx.div hc.lift
  have hi := ((ht.div hM.lift).mul hN.lift).add hp
  exact flatMap_range_mem_FP' ((hr.mul hM).mul hc)
    (FPPred.ite_mem_FP (hk.and (FPPred.lt hp hN.lift))
      (F.ent_FP hz hx hc.lift hi (UnaryFn.idx.mod hc.lift)) (F.zero_FP' hz))

variable {M : ℕ}

private theorem reindexCoeffWindowS_enc (S : Matrix (Fin m × Fin N) (Fin n) (F.K z))
    (pick : ℕ → ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    reindexCoeffWindowS F z (coeffWindowCode F S) m n N M pick keep =
      coeffWindowCode F (N := M) (Matrix.of fun i j =>
        if h : keep i.2.val ∧ pick i.2.val < N then S (i.1, ⟨pick i.2.val, h.2⟩) j else 0) := by
  unfold reindexCoeffWindowS
  conv_rhs => unfold coeffWindowCode congruenceMatrixCode FieldCode.matEnc
  refine List.flatMap_congr fun t ht => ?_
  let tj : Fin ((m * M) * n) := ⟨t, List.mem_range.mp ht⟩
  let ij : Fin (m * M) × Fin n := finProdFinEquiv.symm tj
  let re : Fin m × Fin M := finProdFinEquiv.symm ij.1
  change (if keep re.2.val ∧ pick re.2.val < N then
    F.ent z (coeffWindowCode F S) n (re.1.val * N + pick re.2.val) ij.2.val else F.zero z) =
      F.enc z (CanonFP.padRect _ ij.1.val ij.2.val)
  unfold CanonFP.padRect
  rw [dite_eq_left (And.intro ij.1.isLt ij.2.isLt)]
  change _ = F.enc z (if h : keep re.2.val ∧ pick re.2.val < N then
    S (re.1, ⟨pick re.2.val, h.2⟩) ij.2 else 0)
  by_cases h : keep re.2.val ∧ pick re.2.val < N
  · rw [ite_eq_left h, dite_eq_left h, coeffWindowCode_entry F S re.1 ⟨pick re.2.val, h.2⟩ ij.2]
  · rw [ite_eq_right h, dite_eq_right h, F.zero_eq]

/-- Drop the indicated positions from each encoded coefficient window. -/
def dropCoeffWindowS (z X : List Bool) (m n N M d : ℕ) : List Bool :=
  reindexCoeffWindowS F z X m n N M (d + ·) (fun _ => True)

/-- Insert zero coefficients in each encoded window at all odd exponents. -/
def doubleCoeffWindowS (z X : List Bool) (m n N : ℕ) : List Bool :=
  reindexCoeffWindowS F z X m n N (2 * N) (· / 2) (fun e => e % 2 = 0)

/-- Dropping leading indices from a window takes polynomial time. -/
theorem dropCoeffWindowS_FP {Z X : List Bool → List Bool} {m n N M d : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N)
    (hM : UnaryFn M) (hd : UnaryFn d) :
    (fun q => dropCoeffWindowS F (Z q) (X q) (m q) (n q) (N q) (M q) (d q)) ∈ FP :=
  reindexCoeffWindowS_FP F hZ hX hm hn hN hM (hd.lift.add ((UnaryFn.idx.div hn.lift).mod hM.lift))
    ((FPPred.eq (UnaryFn.const 0) (UnaryFn.const 0)).of_iff fun _ => by simp)

/-- Doubling a window takes polynomial time. -/
theorem doubleCoeffWindowS_FP {Z X : List Bool → List Bool} {m n N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N) :
    (fun q => doubleCoeffWindowS F (Z q) (X q) (m q) (n q) (N q)) ∈ FP := by
  have hM := (UnaryFn.const 2).mul hN
  have he := (UnaryFn.idx.div hn.lift).mod hM.lift
  exact reindexCoeffWindowS_FP F hZ hX hm hn hN hM (he.div (UnaryFn.const 2))
    (FPPred.eq (he.mod (UnaryFn.const 2)) (UnaryFn.const 0))

/-- Dropping on codes drops the leading indices of the window. -/
theorem dropCoeffWindowS_enc (S : Matrix (Fin m × Fin N) (Fin n) (F.K z)) (d : ℕ) :
    dropCoeffWindowS F z (coeffWindowCode F S) m n N M d =
      coeffWindowCode F (dropCoeffWindow (M := M) d S) := by
  rw [dropCoeffWindowS, reindexCoeffWindowS_enc]
  congr 1
  ext i j
  simp [dropCoeffWindow]

/-- Doubling on codes doubles the window. -/
theorem doubleCoeffWindowS_enc (S : Matrix (Fin m × Fin N) (Fin n) (F.K z)) :
    doubleCoeffWindowS F z (coeffWindowCode F S) m n N =
        coeffWindowCode F (doubleCoeffWindow S) := by
  rw [doubleCoeffWindowS, reindexCoeffWindowS_enc]
  congr 1
  refine Matrix.ext fun i j => ?_
  have h : i.2.val / 2 < N := by have hlt := i.2.isLt; omega
  simp only [Matrix.of_apply, doubleCoeffWindow, h, and_true]
  split_ifs <;> rfl

end Counting.FixedJoin
