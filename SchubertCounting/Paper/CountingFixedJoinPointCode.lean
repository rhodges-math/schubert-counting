
module

public import SchubertCounting.Paper.CountingFixedJoinProductWindows
public import SchubertCounting.Paper.CountingJoinCongruenceBlocked
public import SchubertCounting.LinearProgramming.Vectors.Matrix

/-! # Coded constant tuples at base and join points -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming Matrix

/-- Base first, then individual joins by letter, then the simultaneous join. -/
def JoinPoint.codeIndex {l : ℕ} : JoinPoint (Fin l) → ℕ
  | .base => 0
  | .individual p => p.val + 1
  | .simultaneous => l + 1

/-- The base copy count is unchanged, and each join has two copies. -/
def joinPointSizeS (h p : ℕ) : ℕ := if p = 0 then h else h + h

/-- The coded size of a join point is its size. -/
theorem joinPointSizeS_eq {l : ℕ} (h : ℕ) (p : JoinPoint (Fin l)) :
    joinPointSizeS h p.codeIndex = p.size h := by
  cases p <;> simp [joinPointSizeS, JoinPoint.codeIndex, JoinPoint.size]

/-- The coded size is polynomial-time in unary. -/
theorem joinPointSizeS_unary {H P : List Bool → ℕ} (hh : UnaryFn H) (hp : UnaryFn P) :
    UnaryFn fun z => joinPointSizeS (H z) (P z) :=
  UnaryFn.ite (FPPred.eq hp (UnaryFn.const 0)) hh (hh.add hh)


variable (F : FieldCode)

/-- The base letter matrices are stored with letter and row as the matrix row index. -/
def baseTupleEntryS (z X : List Bool) (h l i j : ℕ) : List Bool :=
  F.ent z X h (l * h + i) j

/-- Read a constant letter at a base or join point. Letter zero is the identity. -/
def joinTupleEntryS (z X : List Bool) (h l p e k i j : ℕ) : List Bool :=
  if k = 0 then
    if i = j then F.one z else F.zero z
  else if i / h = j / h then
    baseTupleEntryS F z X h (k - 1) (i % h) (j % h)
  else if i < h ∧ h ≤ j ∧ j % h = e then
    if p = l + 1 then baseTupleEntryS F z X h (k - 1) i e
    else if p = k ∧ i = e then F.one z else F.zero z
  else F.zero z

section Complexity

variable {Z X : List Bool → List Bool} {H L P E K I J : List Bool → ℕ}

private theorem baseTupleEntryS_FP (hz : Z ∈ FP) (hx : X ∈ FP) (hh : UnaryFn H)
    (hl : UnaryFn L) (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun z => baseTupleEntryS F (Z z) (X z) (H z) (L z) (I z) (J z)) ∈ FP :=
  F.ent_FP hz hx hh ((hl.mul hh).add hi) hj

/-- Reading an entry of a joined tuple takes polynomial time. -/
theorem joinTupleEntryS_FP (hz : Z ∈ FP) (hx : X ∈ FP) (hh : UnaryFn H)
    (hl : UnaryFn L) (hp : UnaryFn P) (he : UnaryFn E) (hk : UnaryFn K)
    (hi : UnaryFn I) (hj : UnaryFn J) :
    (fun z => joinTupleEntryS F (Z z) (X z) (H z) (L z) (P z) (E z) (K z) (I z) (J z)) ∈ FP := by
  have h0 := F.zero_FP' hz
  have h1 := F.one_FP' hz
  have hLetter := hk.sub (UnaryFn.const 1)
  have hDiag := baseTupleEntryS_FP F hz hx hh hLetter (hi.mod hh) (hj.mod hh)
  have hSim := baseTupleEntryS_FP F hz hx hh hLetter hi he
  exact FPPred.ite_mem_FP (FPPred.eq hk (UnaryFn.const 0))
    (FPPred.ite_mem_FP (FPPred.eq hi hj) h1 h0)
    (FPPred.ite_mem_FP (FPPred.eq (hi.div hh) (hj.div hh)) hDiag
      (FPPred.ite_mem_FP ((FPPred.lt hi hh).and ((FPPred.le hh hj).and (FPPred.eq (hj.mod hh) he)))
        (FPPred.ite_mem_FP (FPPred.eq hp (hl.add (UnaryFn.const 1))) hSim
          (FPPred.ite_mem_FP ((FPPred.eq hp hk).and (FPPred.eq hi he)) h1 h0)) h0))


end Complexity

/-- Write the current constant tuple in the target format used by the blocked join solver. -/
def joinTupleCodeS (z X : List Bool) (h l p e : ℕ) : List Bool :=
  let q := joinPointSizeS h p
  (List.range ((l + 1) * q * q)).flatMap fun v =>
    fitTo (F.w z) (joinTupleEntryS F z X h l p e (v / q / q) (v / q % q) (v % q))

/-- Writing a joined tuple takes polynomial time. -/
theorem joinTupleCodeS_FP {Z X : List Bool → List Bool} {H L P E : List Bool → ℕ}
    (hz : Z ∈ FP) (hx : X ∈ FP) (hh : UnaryFn H) (hl : UnaryFn L) (hp : UnaryFn P)
    (he : UnaryFn E) :
    (fun z => joinTupleCodeS F (Z z) (X z) (H z) (L z) (P z) (E z)) ∈ FP := by
  have hq := joinPointSizeS_unary hh hp
  have ht := UnaryFn.idx.div hq.lift
  exact flatMap_range_mem_FP' (((hl.add (UnaryFn.const 1)).mul hq).mul hq)
    (fitTo_mem_FP (F.w_unary.comp (mem_FP_comp pairFst_mem_FP hz))
      (joinTupleEntryS_FP F (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP hx)
      hh.lift hl.lift hp.lift he.lift (ht.div hq.lift) (ht.mod hq.lift) (UnaryFn.idx.mod hq.lift)))


section Correctness

variable {z X : List Bool} {l h : ℕ}
variable (T : Fin l → Matrix (Fin h) (Fin h) (F.K z))
variable (hT : ∀ (k : Fin l) (i j : Fin h), baseTupleEntryS F z X h k.val i.val j.val =
    F.enc z (T k i j))

private theorem joinPointTuple_none (e : Fin h) (p : JoinPoint (Fin l)) :
    joinPointTuple T e p none = 1 := by
  cases p with
  | base => rfl
  | individual _ => exact Matrix.fromBlocks_one
  | simultaneous => exact Matrix.fromBlocks_one

private theorem leftFinDiv (i : Fin h) : i.val / h = 0 ∧ i.val % h = i.val :=
  ⟨Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt⟩

private theorem rightFinDiv (i : Fin h) : (h + i.val) / h = 1 ∧ (h + i.val) % h = i.val := by
  simpa only [one_mul] using FieldCode.div_mod_pos (a := 1) i.isLt

include hT

private theorem constantJoinEntryS_enc (e : Fin h) (p : ℕ) (k : Fin l) (i j : Fin h ⊕ Fin h) :
    joinTupleEntryS F z X h l p e.val (k.val + 1) (finSumFinEquiv i).val (finSumFinEquiv j).val =
      F.enc z (fromBlocks (T k)
        (if p = l + 1 then T k * Matrix.single e e 1
         else if p = k.val + 1 then Matrix.single e e 1 else 0) 0 (T k) i j) := by
  rcases i with i | i <;> rcases j with j | j
  · simpa [joinTupleEntryS, leftFinDiv i, leftFinDiv j] using hT k i j
  · have hi := leftFinDiv i
    have hj := rightFinDiv j
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd,
      fromBlocks_apply₁₂, joinTupleEntryS, Nat.succ_ne_zero, ite_false, hi.1, hj.1,
          hj.2, zero_ne_one,
      Nat.add_sub_cancel]
    have hkl : k.val ≠ l := Nat.ne_of_lt k.isLt
    by_cases he : j = e
    · subst j
      have hge : h ≤ h + e.val := by omega
      simp only [i.isLt, hge, and_self, ite_true]
      by_cases hp : p = l + 1
      · rw [ite_eq_left hp, ite_eq_left hp, mul_single_apply_same, mul_one]
        exact hT k i e
      · by_cases hk : p = k.val + 1
        · by_cases hi' : i = e
          · subst i
            simp [hk, hkl, F.one_eq]
          · have hi'' : i.val ≠ e.val := fun he => hi' (Fin.ext he)
            simp [hk, hkl, hi'', Ne.symm hi', F.zero_eq, Matrix.single]
        · simp [hp, hk, F.zero_eq]
    · have he' : j.val ≠ e.val := fun hh => he (Fin.ext hh)
      simp only [he', and_false, ite_false]
      by_cases hp : p = l + 1
      · rw [ite_eq_left hp, Matrix.mul_single_apply_of_ne (1 : F.K z) e e i j he (T k), F.zero_eq]
      · by_cases hk : p = k.val + 1
        · simp [hk, hkl, F.zero_eq, Matrix.single, Ne.symm he]
        · simp [hp, hk, F.zero_eq]
  · have hnot : ¬ h + i.val < h := by omega
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd,
      fromBlocks_apply₂₁, Matrix.zero_apply, joinTupleEntryS, Nat.succ_ne_zero, ite_false,
      (leftFinDiv j).1, (rightFinDiv i).1, one_ne_zero, hnot, false_and, F.zero_eq]
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, fromBlocks_apply₂₂, joinTupleEntryS,
      Nat.succ_ne_zero, ite_false, (rightFinDiv i).1, (rightFinDiv i).2, (rightFinDiv j).1,
      (rightFinDiv j).2, ite_true, Nat.add_sub_cancel]
    exact hT k i j


/-- Each coded letter is the corresponding entry of the constant join tuple. -/
theorem joinTupleEntryS_enc (e : Fin h) (p : JoinPoint (Fin l)) (k : Fin (l + 1))
    (i j : p.Index h) :
    joinTupleEntryS F z X h l p.codeIndex e.val k.val ((p.finIndex h).symm i).val
      ((p.finIndex h).symm j).val = F.enc z (joinPointTuple T e p (finSuccEquiv l k) i j) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · have he : ((p.finIndex h).symm i).val = ((p.finIndex h).symm j).val ↔ i = j :=
      ⟨fun hh => (p.finIndex h).symm.injective (Fin.ext hh), fun hh =>
          congrArg (fun x : p.Index h => ((p.finIndex h).symm x).val) hh⟩
    rw [finSuccEquiv_zero, joinPointTuple_none]
    simp only [joinTupleEntryS, Fin.val_zero, ite_true, he, Matrix.one_apply]
    split_ifs <;> first | exact F.one_eq z | exact F.zero_eq z
  · cases p with
    | base =>
      change joinTupleEntryS F z X h l 0 e.val (k.val + 1) i.val j.val = F.enc z (T k i j)
      simp only [joinTupleEntryS, Nat.succ_ne_zero, ite_false, (leftFinDiv i).1, (leftFinDiv j).1,
        ite_true, (leftFinDiv i).2, (leftFinDiv j).2, Nat.add_sub_cancel]
      exact hT k i j


    | individual c =>
      have hno : c.val + 1 ≠ l + 1 := by have hc := c.isLt; omega
      have he : c.val + 1 = k.val + 1 ↔ k = c := by
        constructor
        · intro he
          exact Fin.ext (by omega)
        · rintro rfl
          rfl
      change joinTupleEntryS F z X h l (c.val + 1) e.val (k.val + 1)
        (finSumFinEquiv i).val (finSumFinEquiv j).val =
          F.enc z (fromBlocks (T k) (individual c e k) 0 (T k) i j)
      rw [constantJoinEntryS_enc F T hT e (c.val + 1) k i j, ite_eq_right hno]
      unfold individual
      by_cases hk : k = c
      · rw [ite_eq_left (he.mpr hk), ite_eq_left hk]
      · rw [ite_eq_right (fun hh => hk (he.mp hh)), ite_eq_right hk]
    | simultaneous =>
      change joinTupleEntryS F z X h l (l + 1) e.val (k.val + 1)
        (finSumFinEquiv i).val (finSumFinEquiv j).val =
          F.enc z (fromBlocks (T k) (T k * Matrix.single e e 1) 0 (T k) i j)
      exact (constantJoinEntryS_enc F T hT e (l + 1) k i j).trans (by rw [ite_eq_left rfl])




/-- Read a packed target coefficient at its named letter and copy indices. -/
theorem joinTupleCodeS_read (e : Fin h) (p : JoinPoint (Fin l)) (k : Fin (l + 1))
    (i j : Fin (p.size h)) :
    F.ent z (joinTupleCodeS F z X h l p.codeIndex e.val) (p.size h)
      (k.val * p.size h + i.val) j.val =
      F.enc z (joinPointTuple T e p (finSuccEquiv l k) (p.finIndex h i) (p.finIndex h j)) := by
  have hi := FieldCode.div_mod_pos (a := k.val) i.isLt
  have hj := FieldCode.div_mod_pos (a := k.val * p.size h + i.val) j.isLt
  have hk := mul_add_lt (mul_add_lt k.isLt i.isLt) j.isLt
  unfold joinTupleCodeS FieldCode.ent
  rw [joinPointSizeS_eq, blockOf_flatMap (fun _ => length_fitTo _ _) _ _ hk, hj.1, hj.2, hi.1, hi.2]
  have he := joinTupleEntryS_enc F T hT e p k (p.finIndex h i) (p.finIndex h j)
  simp only [Equiv.symm_apply_apply] at he
  rw [he, fitTo_of_length (F.length_enc _ _)]

end Correctness

end Counting.FixedJoin
