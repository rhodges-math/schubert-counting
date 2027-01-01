
module

public import SchubertCounting.Paper.CountingJoinCongruenceBlocked
public import SchubertCounting.Paper.CountingJoinCongruenceFinite

/-! # Constructing the scalar coefficient congruence with passive blocks -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming

/-- The dimensions and pivot of one finite join solve. -/
structure JoinSolveShape where
  /-- The number of letters. -/
  letters : ℕ
  /-- The dimension of the source blocks. -/
  source : ℕ
  /-- The dimension of the target blocks. -/
  target : ℕ
  /-- The dimension of the passive blocks. -/
  passive : ℕ
  /-- The number of retained degrees. -/
  precision : ℕ
  /-- The index of the anchor row. -/
  anchor : ℕ
  /-- The degree shift of the solve. -/
  shift : ℕ

namespace JoinSolveShape

/-- Convolution rows and columns carry a coefficient index and a passive index. -/
def unknowns (d : JoinSolveShape) : ℕ :=
  ((d.source * d.target) * d.precision) * d.passive

/-- The right-hand columns and output columns carry only the target and passive indices. -/
def columns (d : JoinSolveShape) : ℕ := d.target * d.passive

/-- The output rows carry the target, degree, and passive indices. -/
def rows (d : JoinSolveShape) : ℕ := (d.target * d.precision) * d.passive

end JoinSolveShape

variable (F : FieldCode)

/-- Read one stored scalar coefficient. Point zero is the base; the last point is the
simultaneous join. Rows are ordered point, active row, degree, then passive row. -/
def joinWindowEntryS (z W : List Bool) (d : JoinSolveShape) (p i t j u v : ℕ) : List Bool :=
  F.ent z W (d.source * d.passive) (((p * d.source + i) * d.precision + t) * d.passive + u)
    (j * d.passive + v)

/-- The coded contracted window entry: at letter zero the simultaneous join plus the base at the
anchor row, otherwise the negated individual window. -/
def joinContractEntryS (z W : List Bool) (d : JoinSolveShape)
    (l i t j u v : ℕ) : List Bool :=
  if l = 0 then
    F.addC z (joinWindowEntryS F z W d (d.letters + 1) i t j u v)
      (if i = d.anchor then joinWindowEntryS F z W d 0 d.anchor t j u v else F.zero z)
  else F.sub z (F.zero z) (joinWindowEntryS F z W d l i t j u v)


/-- The coded entry of the convolution system matrix, pairing contracted windows with the target
tuple `Y` shifted by the digits `bits`. -/
def joinSystemEntryS (z W Y bits : List Bool) (d : JoinSolveShape) (r c : ℕ) : List Bool :=
  let a := r / d.passive / d.precision
  let b := c / d.passive / d.precision
  let t := r / d.passive % d.precision
  let s := c / d.passive % d.precision
  if s ≤ t then
    F.sumC z (fun l =>
      let k := (bits[l]?.getD false).toNat
      if k ≤ t - s then
        F.mul z (joinContractEntryS F z W d l (a / d.target) (t - s - k) (b / d.target)
          (r % d.passive) (c % d.passive))
          (F.ent z Y d.target (l * d.target + a % d.target) (b % d.target))
      else F.zero z) (d.letters + 1)
  else F.zero z

/-- The coded entry of the right-hand columns: the shifted base window at the anchor column. -/
def joinInputEntryS (z W : List Bool) (d : JoinSolveShape) (r c : ℕ) : List Bool :=
  let a := r / d.passive / d.precision
  let t := r / d.passive % d.precision
  if d.shift ≤ t ∧ a % d.target = c / d.passive then
    joinWindowEntryS F z W d 0 (a / d.target) (t - d.shift) d.anchor
      (r % d.passive) (c % d.passive)
  else F.zero z

/-- The coded entry of the readback matrix: the shifted base window in the anchor row. -/
def joinReadEntryS (z W : List Bool) (d : JoinSolveShape) (r c : ℕ) : List Bool :=
  let a := r / d.passive / d.precision
  let b := c / d.passive / d.precision
  let t := r / d.passive % d.precision
  let s := c / d.passive % d.precision
  if s + d.shift ≤ t ∧ a = b % d.target then
    joinWindowEntryS F z W d 0 d.anchor (t - s - d.shift) (b / d.target)
      (r % d.passive) (c % d.passive)
  else F.zero z

/-- The row-major code of an `m × n` matrix from its coded entries. -/
def matrixEntriesS (m n : ℕ) (entry : ℕ → ℕ → List Bool) : List Bool :=
  (List.range (m * n)).flatMap fun t => entry (t / n) (t % n)

/-- Construct the three coefficient matrices and use the coded congruence solver. -/
def blockedJoinReadS (z W Y bits : List Bool) (d : JoinSolveShape) : List Bool :=
  congruenceReadS F z
    (matrixEntriesS d.unknowns d.unknowns (joinSystemEntryS F z W Y bits d))
    (matrixEntriesS d.unknowns d.columns (joinInputEntryS F z W d))
    (matrixEntriesS d.rows d.unknowns (joinReadEntryS F z W d))
    d.unknowns d.unknowns d.rows d.columns


/-- The loop dimensions and selected positions have unary polynomial-time descriptions. -/
structure JoinSolveShape.Unary (D : List Bool → JoinSolveShape) : Prop where
  letters : UnaryFn fun q => (D q).letters
  source : UnaryFn fun q => (D q).source
  target : UnaryFn fun q => (D q).target
  passive : UnaryFn fun q => (D q).passive
  precision : UnaryFn fun q => (D q).precision
  anchor : UnaryFn fun q => (D q).anchor
  shift : UnaryFn fun q => (D q).shift

private theorem JoinSolveShape.Unary.lift {D : List Bool → JoinSolveShape}
    (h : JoinSolveShape.Unary D) :
    JoinSolveShape.Unary fun q => D (pairFst q) :=
  ⟨h.letters.lift, h.source.lift, h.target.lift, h.passive.lift, h.precision.lift,
    h.anchor.lift, h.shift.lift⟩

section Complexity

variable {Z W Y bits : List Bool → List Bool} {D : List Bool → JoinSolveShape}
variable {P I T J U V R C : List Bool → ℕ}

/-- Reading an entry of a stored window takes polynomial time. -/
theorem joinWindowEntryS_FP (hZ : Z ∈ FP) (hW : W ∈ FP) (h : JoinSolveShape.Unary D)
    (hp : UnaryFn P) (hi : UnaryFn I) (ht : UnaryFn T) (hj : UnaryFn J) (hu : UnaryFn U)
    (hv : UnaryFn V) :
    (fun q => joinWindowEntryS F (Z q) (W q) (D q) (P q) (I q) (T q) (J q) (U q) (V q)) ∈ FP :=
  F.ent_FP hZ hW (h.source.mul h.passive)
    ((((((hp.mul h.source).add hi).mul h.precision).add ht).mul h.passive).add hu)
    ((hj.mul h.passive).add hv)

private theorem joinContractEntryS_FP (hZ : Z ∈ FP) (hW : W ∈ FP) (h : JoinSolveShape.Unary D)
    (hp : UnaryFn P) (hi : UnaryFn I) (ht : UnaryFn T) (hj : UnaryFn J) (hu : UnaryFn U)
    (hv : UnaryFn V) :
    (fun q => joinContractEntryS F (Z q) (W q) (D q) (P q) (I q) (T q) (J q) (U q) (V q)) ∈ FP := by
  have h0 := UnaryFn.const 0
  have hz := F.zero_FP' hZ
  have hs := joinWindowEntryS_FP F hZ hW h (h.letters.add (UnaryFn.const 1)) hi ht hj hu hv
  have hb := joinWindowEntryS_FP F hZ hW h h0 h.anchor ht hj hu hv
  have hL := joinWindowEntryS_FP F hZ hW h hp hi ht hj hu hv
  exact FPPred.ite_mem_FP (FPPred.eq hp h0)
    (F.addC_FP hZ hs (FPPred.ite_mem_FP (FPPred.eq hi h.anchor) hb hz)) (F.sub_FP hZ hz hL)

private theorem joinSystemEntryS_FP (hZ : Z ∈ FP) (hW : W ∈ FP) (hY : Y ∈ FP)
    (hBits : bits ∈ FP) (h : JoinSolveShape.Unary D) (hr : UnaryFn R) (hc : UnaryFn C) :
    (fun q => joinSystemEntryS F (Z q) (W q) (Y q) (bits q) (D q) (R q) (C q)) ∈ FP := by
  have ha := (hr.div h.passive).div h.precision
  have hb := (hc.div h.passive).div h.precision
  have ht := (hr.div h.passive).mod h.precision
  have hs := (hc.div h.passive).mod h.precision
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hW' := mem_FP_comp pairFst_mem_FP hW
  have hY' := mem_FP_comp pairFst_mem_FP hY
  have hBits' := mem_FP_comp pairFst_mem_FP hBits
  have hK : UnaryFn fun q => ((bits (pairFst q))[(pairSnd q).length]?.getD false).toNat :=
    (UnaryFn.ite (FPPred.of_flag (getBit_mem_FP hBits' UnaryFn.idx))
      (UnaryFn.const 1) (UnaryFn.const 0)).of_eq fun q => by
        have hb (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
        exact hb _
  have hh := (ht.sub hs).lift
  have hL := joinContractEntryS_FP F hZ' hW' h.lift UnaryFn.idx (ha.div h.target).lift
    (hh.sub hK) (hb.div h.target).lift (hr.mod h.passive).lift (hc.mod h.passive).lift
  have hC := F.ent_FP hZ' hY' h.target.lift
    ((UnaryFn.idx.mul h.target.lift).add (ha.mod h.target).lift) (hb.mod h.target).lift
  exact FPPred.ite_mem_FP (FPPred.le hs ht)
    (F.sumC_FP hZ (h.letters.add (UnaryFn.const 1))
      (FPPred.ite_mem_FP (FPPred.le hK hh) (F.mul_FP hZ' hL hC) (F.zero_FP' hZ')))
    (F.zero_FP' hZ)


private theorem joinInputEntryS_FP (hZ : Z ∈ FP) (hW : W ∈ FP)
    (h : JoinSolveShape.Unary D) (hr : UnaryFn R) (hc : UnaryFn C) :
    (fun q => joinInputEntryS F (Z q) (W q) (D q) (R q) (C q)) ∈ FP := by
  have ha := (hr.div h.passive).div h.precision
  have ht := (hr.div h.passive).mod h.precision
  exact FPPred.ite_mem_FP
      ((FPPred.le h.shift ht).and (FPPred.eq (ha.mod h.target) (hc.div h.passive)))
    (joinWindowEntryS_FP F hZ hW h (UnaryFn.const 0) (ha.div h.target) (ht.sub h.shift) h.anchor
      (hr.mod h.passive) (hc.mod h.passive)) (F.zero_FP' hZ)

private theorem joinReadEntryS_FP (hZ : Z ∈ FP) (hW : W ∈ FP)
    (h : JoinSolveShape.Unary D) (hr : UnaryFn R) (hc : UnaryFn C) :
    (fun q => joinReadEntryS F (Z q) (W q) (D q) (R q) (C q)) ∈ FP := by
  have ha := (hr.div h.passive).div h.precision
  have hb := (hc.div h.passive).div h.precision
  have ht := (hr.div h.passive).mod h.precision
  have hs := (hc.div h.passive).mod h.precision
  exact FPPred.ite_mem_FP ((FPPred.le (hs.add h.shift) ht).and (FPPred.eq ha (hb.mod h.target)))
    (joinWindowEntryS_FP F hZ hW h (UnaryFn.const 0) h.anchor ((ht.sub hs).sub h.shift)
      (hb.div h.target) (hr.mod h.passive) (hc.mod h.passive)) (F.zero_FP' hZ)

private theorem matrixEntriesS_FP {m n : List Bool → ℕ} {f : List Bool → ℕ → ℕ → List Bool}
    (hm : UnaryFn m) (hn : UnaryFn n)
    (hf : (fun q => f (pairFst q) ((pairSnd q).length / n (pairFst q))
      ((pairSnd q).length % n (pairFst q))) ∈ FP) :
    (fun q => matrixEntriesS (m q) (n q) (f q)) ∈ FP :=
  flatMap_range_mem_FP' (hm.mul hn) hf

/-- Window contraction, matrix formation and the blocked solve have polynomial running time. -/
theorem blockedJoinReadS_FP (hZ : Z ∈ FP) (hW : W ∈ FP) (hY : Y ∈ FP)
    (hBits : bits ∈ FP) (h : JoinSolveShape.Unary D) :
    (fun q => blockedJoinReadS F (Z q) (W q) (Y q) (bits q) (D q)) ∈ FP := by
  have hu := ((h.source.mul h.target).mul h.precision).mul h.passive
  have hc := h.target.mul h.passive
  have hr := (h.target.mul h.precision).mul h.passive
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hw := mem_FP_comp pairFst_mem_FP hW
  have hy := mem_FP_comp pairFst_mem_FP hY
  have hb := mem_FP_comp pairFst_mem_FP hBits
  refine congruenceReadS_FP hZ ?_ ?_ ?_ hu hu hr hc
  · exact matrixEntriesS_FP hu hu
      (joinSystemEntryS_FP F hz hw hy hb h.lift (UnaryFn.idx.div hu.lift) (UnaryFn.idx.mod hu.lift))
  · exact matrixEntriesS_FP hu hc
      (joinInputEntryS_FP F hz hw h.lift (UnaryFn.idx.div hc.lift) (UnaryFn.idx.mod hc.lift))
  · exact matrixEntriesS_FP hr hu
      (joinReadEntryS_FP F hz hw h.lift (UnaryFn.idx.div hu.lift) (UnaryFn.idx.mod hu.lift))

end Complexity


section Correctness

open Matrix

variable {z W Y bits : List Bool} {l h q g N : ℕ}

/-- Stored join windows with `l` letters, `h` source rows, `N` degrees and `g × g` scalar blocks
over `F.K z`. -/
abbrev JoinWindowTypes (F : FieldCode) (z : List Bool) (l h g N : ℕ) :=
  StoredJoinWindows (Fin l) (Matrix (Fin g) (Fin g) (F.K z)) N h

/-- The join solve shape with the given dimensions, anchor `e` and shift `b`. -/
def joinShape (l h q g N : ℕ) (e : Fin h) (b : ℕ) : JoinSolveShape :=
  ⟨l, h, q, g, N, e.val, b⟩

/-- An encoding of the selected base and join entries, target tuple, and digit. -/
structure BlockedJoinCodes (S : JoinWindowTypes F z l h g N) (e : Fin h) (b : ℕ)
    (bit : Option (Fin l) → Bool) (T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z))
    (W Y bits : List Bool) : Prop where
  base : ∀ (i : Fin h) (t : Fin N) (j : Fin h) (u v : Fin g),
    joinWindowEntryS F z W (joinShape l h q g N e b) 0 i.val t.val j.val u.val v.val =
      F.enc z (S.base (i, t) j u v)
  individual : ∀ (p : Fin l) (i : Fin h) (t : Fin N) (j : Fin h) (u v : Fin g),
    joinWindowEntryS F z W (joinShape l h q g N e b) (p.val + 1) i.val t.val j.val u.val v.val =
      F.enc z (S.individual p (i, t) j u v)
  simultaneous : ∀ (i : Fin h) (t : Fin N) (j : Fin h) (u v : Fin g),
    joinWindowEntryS F z W (joinShape l h q g N e b) (l + 1) i.val t.val j.val u.val v.val =
      F.enc z (S.simultaneous (i, t) j u v)
  tuple : ∀ (p : Fin (l + 1)) (i j : Fin q),
    F.ent z Y q (p.val * q + i.val) j.val = F.enc z (T (finSuccEquiv l p) i j)
  digit : ∀ p : Fin (l + 1), (bits[p.val]?.getD false) = bit (finSuccEquiv l p)

private theorem joinContractEntryS_enc {S : JoinWindowTypes F z l h g N} {e : Fin h} {b : ℕ}
    {bit : Option (Fin l) → Bool} {T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z)}
    (hs : BlockedJoinCodes F S e b bit T W Y bits)
    (p : Fin (l + 1)) (i : Fin h) (t : Fin N) (j : Fin h) (u v : Fin g) :
    joinContractEntryS F z W (joinShape l h q g N e b) p.val i.val t.val j.val u.val v.val =
      F.enc z (contractedWindow S.base S.individual S.simultaneous e (finSuccEquiv l p)
          (i, t) j u v) := by
  refine Fin.cases ?_ (fun p => ?_) p
  · rw [finSuccEquiv_zero]
    change (F.addC z (joinWindowEntryS F z W _ (l + 1) i.val t.val j.val u.val v.val)
        (if i.val = e.val then joinWindowEntryS F z W _ 0 e.val t.val j.val u.val v.val
            else F.zero z)) =
      F.enc z ((S.simultaneous (i, t) j + if i = e then S.base (e, t) j else 0) u v)
    by_cases hi : i = e
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl, hs.simultaneous, hs.base, F.addC_enc, Matrix.add_apply]
    · rw [ite_eq_right (fun he => hi (Fin.ext he)), ite_eq_right hi, hs.simultaneous,
        F.zero_eq, F.addC_enc, Matrix.add_apply, Matrix.zero_apply]
  · rw [finSuccEquiv_succ]
    have hNZ : p.succ.val ≠ 0 := Nat.succ_ne_zero _
    unfold joinContractEntryS
    rw [ite_eq_right hNZ]
    change F.sub z (F.zero z) (joinWindowEntryS F z W (joinShape l h q g N e b)
      (p.val + 1) i.val t.val j.val u.val v.val) = F.enc z (-S.individual p (i, t) j u v)
    rw [hs.individual, F.zero_eq, F.sub_enc, zero_sub]


private def joinDomainPos (i : Fin h) (a : Fin q) (t : Fin N) (u : Fin g) : ℕ :=
  (((i.val * q + a.val) * N + t.val) * g + u.val)

private theorem joinDomainPos_decode (i : Fin h) (a : Fin q) (t : Fin N) (u : Fin g) :
    let x := joinDomainPos i a t u
    x / g / N / q = i.val ∧ x / g / N % q = a.val ∧ x / g % N = t.val ∧ x % g = u.val := by
  have hg := FieldCode.div_mod_pos (a := (i.val * q + a.val) * N + t.val) u.isLt
  have hN := FieldCode.div_mod_pos (a := i.val * q + a.val) t.isLt
  have hq := FieldCode.div_mod_pos (a := i.val) a.isLt
  simp only [joinDomainPos, hg.1, hg.2, hN.1, hN.2, hq.1, hq.2, and_self]

private def joinTensorTerm {S : JoinWindowTypes F z l h g N} (e : Fin h)
    (bit : Option (Fin l) → Bool) (T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z))
    (i : Fin h) (a : Fin q) (t : Fin N) (j : Fin h) (u v : Fin g) (c : Fin q)
    (p : Option (Fin l)) : F.K z :=
  if _hp : (bit p).toNat ≤ t.val then
    contractedWindow S.base S.individual S.simultaneous e p
      (i, ⟨t.val - (bit p).toNat, (Nat.sub_le _ _).trans_lt t.isLt⟩) j u v * T p a c
  else 0


private theorem joinSystem_scalar_entry {S : JoinWindowTypes F z l h g N} (e : Fin h)
    (bit : Option (Fin l) → Bool) (T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z))
    (i j : Fin h) (a c : Fin q) (t s : Fin N) (u v : Fin g) :
    finiteJoinSystem S e bit (fun p => (T p).map (Matrix.scalar (Fin g))) ((i, a), t)
        ((j, c), s) u v =
      if _h : s.val ≤ t.val then
        ∑ p, joinTensorTerm F (S := S) e bit T i a
          ⟨t.val - s.val, (Nat.sub_le _ _).trans_lt t.isLt⟩ j u v c p
      else 0 := by
  unfold finiteJoinSystem convolutionWindow
  simp only [Matrix.of_apply]
  split_ifs with h
  · simp only [tensorWindow, Matrix.of_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.mul_diagonal]
    unfold shiftWindow joinTensorTerm
    simp only [Matrix.of_apply]
    split_ifs <;> simp
  · rfl


private theorem joinSystemEntryS_enc {S : JoinWindowTypes F z l h g N} {e : Fin h} {b : ℕ}
    {bit : Option (Fin l) → Bool} {T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z)}
    (hs : BlockedJoinCodes F S e b bit T W Y bits)
    (i j : Fin h) (a c : Fin q) (t s : Fin N) (u v : Fin g) :
    joinSystemEntryS F z W Y bits (joinShape l h q g N e b)
      (joinDomainPos i a t u) (joinDomainPos j c s v) =
      F.enc z (finiteJoinSystem S e bit (fun p => (T p).map (Matrix.scalar (Fin g)))
        ((i, a), t) ((j, c), s) u v) := by
  obtain ⟨hi, ha, ht, hu⟩ := joinDomainPos_decode i a t u
  obtain ⟨hj, hc, hs', hv⟩ := joinDomainPos_decode j c s v
  rw [joinSystem_scalar_entry F]
  unfold joinSystemEntryS
  dsimp only [joinShape]
  simp only [hi, ha, ht, hu, hj, hc, hs', hv]
  split_ifs with h
  · let d : Fin N := ⟨t.val - s.val, (Nat.sub_le _ _).trans_lt t.isLt⟩
    let term := joinTensorTerm F (S := S) e bit T i a d j u v c
    let f (p : ℕ) := if hp : p < l + 1 then term (finSuccEquiv l ⟨p, hp⟩) else 0
    have hsum : (∑ p ∈ Finset.range (l + 1), f p) = ∑ p, term p := by
      rw [← Fin.sum_univ_eq_sum_range, ← (finSuccEquiv l).sum_comp term]
      apply Finset.sum_congr rfl
      intro p _
      unfold f
      rw [dite_eq_left p.isLt]
    rw [← hsum]
    apply F.sumC_enc
    intro p hp
    let k : Fin (l + 1) := ⟨p, hp⟩
    have hbit := hs.digit k
    change (bits[p]?.getD false) = bit (finSuccEquiv l k) at hbit
    rw [hbit]
    simp only [f, hp, dite_true, term, joinTensorTerm, d]
    split_ifs with hk
    · let j' : Fin N := ⟨t.val - s.val - (bit (finSuccEquiv l k)).toNat,
        (Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt t.isLt)⟩
      exact (congrArg₂ (F.mul z) (joinContractEntryS_enc F hs k i j' j u v)
        (hs.tuple k a c)).trans (F.mul_enc z _ _)
    · exact F.zero_eq z
  · exact F.zero_eq z



private theorem joinInputEntryS_enc {S : JoinWindowTypes F z l h g N} {e : Fin h} {b : ℕ}
    {bit : Option (Fin l) → Bool} {T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z)}
    (hs : BlockedJoinCodes F S e b bit T W Y bits)
    (i : Fin h) (a c : Fin q) (t : Fin N) (u v : Fin g) :
    joinInputEntryS F z W (joinShape l h q g N e b) (joinDomainPos i a t u) (c.val * g + v.val) =
      F.enc z (finiteJoinCols S e b ((i, a), t) c u v) := by
  obtain ⟨hi, ha, ht, hu⟩ := joinDomainPos_decode i a t u
  have hc := FieldCode.div_mod_pos (a := c.val) v.isLt
  unfold joinInputEntryS finiteJoinCols shiftWindow repeatBaseColWindow
  dsimp only [joinShape]
  simp only [hi, ha, ht, hu, hc.1, hc.2, Matrix.of_apply]
  by_cases hb : b ≤ t.val
  · by_cases he : a = c
    · subst c
      rw [ite_eq_left ⟨hb, rfl⟩, dite_eq_left hb, ite_eq_left rfl]
      exact hs.base i ⟨t.val - b, (Nat.sub_le _ _).trans_lt t.isLt⟩ e u v
    · have he' : a.val ≠ c.val := fun hh => he (Fin.ext hh)
      simp [hb, he, he', F.zero_eq]
  · simp [hb, F.zero_eq]


private theorem joinReadEntryS_enc {S : JoinWindowTypes F z l h g N} {e : Fin h} {b : ℕ}
    {bit : Option (Fin l) → Bool} {T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z)}
    (hs : BlockedJoinCodes F S e b bit T W Y bits)
    (j : Fin h) (a c : Fin q) (t s : Fin N) (u v : Fin g) :
    joinReadEntryS F z W (joinShape l h q g N e b) ((a.val * N + t.val) * g + u.val)
      (joinDomainPos j c s v) =
      F.enc z (finiteJoinReadback S e b (a, t) ((j, c), s) u v) := by
  have hg := FieldCode.div_mod_pos (a := a.val * N + t.val) u.isLt
  have hN := FieldCode.div_mod_pos (a := a.val) t.isLt
  obtain ⟨hj, hc, hs', hv⟩ := joinDomainPos_decode j c s v
  unfold joinReadEntryS finiteJoinReadback convolutionWindow shiftWindow repeatBaseRowWindow
  dsimp only [joinShape]
  simp only [hg.1, hg.2, hN.1, hN.2, hj, hc, hs', hv, Matrix.of_apply]
  by_cases hd : s.val ≤ t.val
  · by_cases hb : b ≤ t.val - s.val
    · have hle : s.val + b ≤ t.val := by omega
      by_cases he : a = c
      · subst c
        rw [ite_eq_left ⟨hle, rfl⟩, dite_eq_left hd, dite_eq_left hb, ite_eq_left rfl]
        exact hs.base e ⟨t.val - s.val - b, (Nat.sub_le _ _).trans_lt
          ((Nat.sub_le _ _).trans_lt t.isLt)⟩ j u v
      · have he' : a.val ≠ c.val := fun hh => he (Fin.ext hh)
        simp [hd, hb, he, he', F.zero_eq]
    · have hle : ¬ s.val + b ≤ t.val := by omega
      simp [hd, hb, hle, F.zero_eq]
  · have hle : ¬ s.val + b ≤ t.val := by omega
    simp [hd, hle, F.zero_eq]


private theorem coefficientProductIndex_symm_val {a b : ℕ} {A B : Type*}
    (e : Fin a ≃ A) (f : Fin b ≃ B) (i : A) (j : B) :
    ((coefficientProductIndex e f).symm (i, j)).val = (e.symm i).val * b + (f.symm j).val := by
  change (f.symm j).val + b * (e.symm i).val = _
  ac_rfl

private def joinDomainEnum (h q N g : ℕ) :
    Fin (((h * q) * N) * g) ≃ (((Fin h × Fin q) × Fin N) × Fin g) :=
  coefficientProductIndex
    (coefficientProductIndex (coefficientProductIndex (Equiv.refl _) (Equiv.refl _)) (Equiv.refl _))
    (Equiv.refl _)

/-- Row-major enumeration of the readback rows `(Fin q × Fin N) × Fin g`. -/
def joinRowsEnum (q N g : ℕ) :
    Fin ((q * N) * g) ≃ ((Fin q × Fin N) × Fin g) :=
  coefficientProductIndex (coefficientProductIndex (Equiv.refl _) (Equiv.refl _)) (Equiv.refl _)

/-- Row-major enumeration of the readback columns `Fin q × Fin g`. -/
def joinColsEnum (q g : ℕ) : Fin (q * g) ≃ (Fin q × Fin g) :=
  coefficientProductIndex (Equiv.refl _) (Equiv.refl _)

/-- The code of the coefficient readback, keeping the passive rows inside each degree. -/
def blockedJoinWindowCode (A : Matrix (Fin q × Fin N) (Fin q) (Matrix (Fin g) (Fin g) (F.K z))) :
    List Bool :=
  congruenceMatrixCode (F := F) (z := z) (joinRowsEnum q N g) (joinColsEnum q g) (flatMat A)



/-- Decode a scalar entry of a blocked congruence readback. -/
theorem blockedJoinWindowCode_entry
    (O : Matrix (Fin q × Fin N) (Fin q) (Matrix (Fin g) (Fin g) (F.K z)))
    (a c : Fin q) (t : Fin N) (u v : Fin g) :
    F.ent z (blockedJoinWindowCode F O) (q * g)
      ((a.val * N + t.val) * g + u.val) (c.val * g + v.val) = F.enc z (O (a, t) c u v) := by
  let i := (joinRowsEnum q N g).symm ((a, t), u)
  let j := (joinColsEnum q g).symm (c, v)
  have hi : i.val = (a.val * N + t.val) * g + u.val := by
    simp only [i, joinRowsEnum, coefficientProductIndex_symm_val, Equiv.refl_symm, Equiv.refl_apply]
  have hj : j.val = c.val * g + v.val := by
    simp only [j, joinColsEnum, coefficientProductIndex_symm_val, Equiv.refl_symm, Equiv.refl_apply]
  rw [← hi, ← hj]
  unfold blockedJoinWindowCode congruenceMatrixCode
  rw [FieldCode.ent_matEnc i.isLt j.isLt]
  simp only [CanonFP.padRect, dite_eq_left (And.intro i.isLt j.isLt), Matrix.submatrix_apply]
  rw [show joinRowsEnum q N g i = ((a, t), u) from (joinRowsEnum q N g).apply_symm_apply _,
    show joinColsEnum q g j = (c, v) from (joinColsEnum q g).apply_symm_apply _]
  rfl

private theorem matrixEntriesS_eq {m n : ℕ} {A B : Type*}
    (em : Fin m ≃ A) (en : Fin n ≃ B) (f : ℕ → ℕ → List Bool) (M : Matrix A B (F.K z))
    (hf : ∀ i j, f i.val j.val = F.enc z (M (em i) (en j))) :
    matrixEntriesS m n f = congruenceMatrixCode (F := F) (z := z) em en M := by
  unfold matrixEntriesS congruenceMatrixCode FieldCode.matEnc
  apply List.flatMap_congr
  intro t ht
  have hx := List.mem_range.mp ht
  have hn : 0 < n := by
    by_contra! hn
    have hn' : n = 0 := by omega
    simp [hn'] at hx
  have hi := (Nat.div_lt_iff_lt_mul hn).mpr hx
  have hj := Nat.mod_lt t hn
  simp only [CanonFP.padRect, dite_eq_left (And.intro hi hj), Matrix.submatrix_apply]
  exact hf ⟨t / n, hi⟩ ⟨t % n, hj⟩


/-- The coded blocked solver returns the specified window whenever the finite congruence
has a solution and the readback is independent of the solution. -/
theorem blockedJoinReadS_enc {S : JoinWindowTypes F z l h g N} {e : Fin h} {b : ℕ}
    {bit : Option (Fin l) → Bool} {T : Option (Fin l) → Matrix (Fin q) (Fin q) (F.K z)}
    (hs : BlockedJoinCodes F S e b bit T W Y bits)
    (O : Matrix (Fin q × Fin N) (Fin q) (Matrix (Fin g) (Fin g) (F.K z)))
    (ho :
      let L := finiteJoinSystem S e bit (fun p => (T p).map (Matrix.scalar (Fin g)))
      let B := finiteJoinCols (β := Fin q) S e b
      let C := finiteJoinReadback (β := Fin q) S e b
      (∃ X, L * X = B) ∧ ∀ X, L * X = B → C * X = O) :
    blockedJoinReadS F z W Y bits (joinShape l h q g N e b) = blockedJoinWindowCode F O := by
  let d := joinShape l h q g N e b
  let en := joinDomainEnum h q N g
  let er := joinRowsEnum q N g
  let ec := joinColsEnum q g
  let L := finiteJoinSystem S e bit (fun p => (T p).map (Matrix.scalar (Fin g)))
  let B := finiteJoinCols (β := Fin q) S e b
  let C := finiteJoinReadback (β := Fin q) S e b

  have hL : matrixEntriesS (h * q * N * g) (h * q * N * g) (joinSystemEntryS F z W Y bits d) =
      congruenceMatrixCode (F := F) (z := z) en en (flatMat L) := by
    apply matrixEntriesS_eq
    intro i j
    obtain ⟨⟨⟨⟨i, a⟩, t⟩, u⟩, rfl⟩ := en.symm.surjective i
    obtain ⟨⟨⟨⟨j, c⟩, s⟩, v⟩, rfl⟩ := en.symm.surjective j
    simp only [en.apply_symm_apply]
    simpa only [d, en, joinDomainEnum, coefficientProductIndex_symm_val, Equiv.refl_symm,
      Equiv.refl_apply, flatMat, L, joinDomainPos] using
        joinSystemEntryS_enc F hs i j a c t s u v
  have hB : matrixEntriesS (h * q * N * g) (q * g) (joinInputEntryS F z W d) =
      congruenceMatrixCode (F := F) (z := z) en ec (flatMat B) := by
    apply matrixEntriesS_eq
    intro i j
    obtain ⟨⟨⟨⟨i, a⟩, t⟩, u⟩, rfl⟩ := en.symm.surjective i
    obtain ⟨⟨c, v⟩, rfl⟩ := ec.symm.surjective j
    simp only [en.apply_symm_apply, ec.apply_symm_apply]
    simpa only [d, en, ec, joinDomainEnum, joinColsEnum, coefficientProductIndex_symm_val,
      Equiv.refl_symm, Equiv.refl_apply, flatMat, B, joinDomainPos] using
        joinInputEntryS_enc F hs i a c t u v

  have hC : matrixEntriesS (q * N * g) (h * q * N * g) (joinReadEntryS F z W d) =
      congruenceMatrixCode (F := F) (z := z) er en (flatMat C) := by
    apply matrixEntriesS_eq
    intro i j
    obtain ⟨⟨⟨a, t⟩, u⟩, rfl⟩ := er.symm.surjective i
    obtain ⟨⟨⟨⟨j, c⟩, s⟩, v⟩, rfl⟩ := en.symm.surjective j
    simp only [er.apply_symm_apply, en.apply_symm_apply]
    simpa only [d, er, en, joinRowsEnum, joinDomainEnum, coefficientProductIndex_symm_val,
      Equiv.refl_symm, Equiv.refl_apply, flatMat, C, joinDomainPos] using
        joinReadEntryS_enc F hs j a c t s u v
  unfold blockedJoinReadS
  change congruenceReadS F z
    (matrixEntriesS (h * q * N * g) (h * q * N * g) (joinSystemEntryS F z W Y bits d))
    (matrixEntriesS (h * q * N * g) (q * g) (joinInputEntryS F z W d))
    (matrixEntriesS (q * N * g) (h * q * N * g) (joinReadEntryS F z W d))
    (h * q * N * g) (h * q * N * g) (q * N * g) (q * g) = _
  rw [hL, hB, hC]
  change _ = congruenceMatrixCode er ec (flatMat O)
  apply congruenceReadS_matrix
  obtain ⟨⟨X, hX⟩, hOut⟩ := ho
  refine ⟨⟨flatMat X, by rw [← flatMatBlk_mul]; exact congrArg flatMat hX⟩, ?_⟩
  intro V hV
  let V' : Matrix ((Fin h × Fin q) × Fin N) (Fin q) (Matrix (Fin g) (Fin g) (F.K z)) :=
    fun i j u v => V (i, u) (j, v)
  have he : L * V' = B := by
    refine Matrix.ext fun i j => Matrix.ext fun u v => ?_
    have hr : flatMat (L * V') = flatMat B := by
      rw [flatMatBlk_mul]
      exact hV
    exact congrArg (fun A => A (i, u) (j, v)) hr
  change flatMat C * flatMat V' = flatMat O
  rw [← flatMatBlk_mul]
  exact congrArg flatMat (hOut V' he)

end Correctness

end Counting.FixedJoin
