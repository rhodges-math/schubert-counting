module

public import SchubertCounting.Paper.CountingFPSkewOps

/-!
# Elimination on codes of full canonical forms

The elimination over `𝔻_K` written on strings. A matrix with `Nr` rows and `Nc` columns of
elements of `𝔻_K` is stored row by row, each entry as a pivot flag followed by the code of a
full canonical form (`Counting.SkewFP.canonCode`). One step (`Counting.SkewFP.CanonOps.stepS`):

1. find the first admissible position in row-major order: row and column not pivoted, allowed
   (`Counting.SkewFP.allowS`: inside the first `M` rows and columns in the first phase, outside
   them in the second), and nonzero by the zero test of the full canonical form;
2. flag it, and replace every entry outside the pivot rows and columns by
   `x_ij - x_{i p₂} x_p⁻¹ x_{p₁ j}`, computed with the canonical arithmetic of `CanonOps`.

A phase is `Nr + 1` steps (`Counting.SkewFP.CanonOps.runS`). The run keeps the length of the
state and is polynomial-time whenever the canonical arithmetic is
(`Counting.SkewFP.CanonOps.runS_FP`).
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity

/-- The allowed positions: inside the first `M` rows and columns in the first phase
(`ph = false`), outside them in the second (`ph = true`). -/
def allowS (ph : Bool) (M r c : ℕ) : Bool :=
  if ph then decide (M ≤ r ∧ M ≤ c) else decide (r < M ∧ c < M)

/-- A bounded existential quantifier over a polynomial-time Boolean test. -/
theorem fpPred_exists_bool {n : List Bool → ℕ} (hn : UnaryFn n) {g : List Bool → ℕ → Bool}
    (hg : (fun y => [g (pairFst y) (pairSnd y).length]) ∈ FP) :
    FPPred fun q => ∃ j < n q, g q j = true :=
  (FPPred.exists_lt hn (p := fun y => g (pairFst y) (pairSnd y).length = true)
    ⟨_, hg, fun _ => Iff.rfl⟩).of_iff fun q => by
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

section Store

variable (F : FieldCode) (G D : List Bool → ℕ)

/-- The width of the code of a full canonical form. -/
def entW (z : List Bool) : ℕ := canonW F z (G z) (D z)

/-- The stored entry `t` (flag and code). -/
def entBlk (z s : List Bool) (t : ℕ) : List Bool := blockOf (entW F G D z + 1) s t

/-- The pivot flag of entry `t`. -/
def entFlag (z s : List Bool) (t : ℕ) : Bool := (entBlk F G D z s t).headD false

/-- The code of entry `t`. -/
def entCode (z s : List Bool) (t : ℕ) : List Bool := (entBlk F G D z s t).tail

/-- Row `r` holds a pivot. -/
def rowPivS (Nc : ℕ) (z s : List Bool) (r : ℕ) : Bool :=
  decide (∃ c < Nc, entFlag F G D z s (r * Nc + c) = true)

/-- Column `c` holds a pivot. -/
def colPivS (Nr Nc : ℕ) (z s : List Bool) (c : ℕ) : Bool :=
  decide (∃ r < Nr, entFlag F G D z s (r * Nc + c) = true)

/-- Position `t` is an admissible pivot. -/
def admS (ph : Bool) (Nr Nc M : ℕ) (z s : List Bool) (t : ℕ) : Bool :=
  !rowPivS F G D Nc z s (t / Nc) && !colPivS F G D Nr Nc z s (t % Nc) &&
    allowS ph M (t / Nc) (t % Nc) && !canonZeroS F z (G z) (D z) (entCode F G D z s t)

/-- The first admissible pivot (`Nr Nc` if none). -/
def pivS (ph : Bool) (Nr Nc M : ℕ) (z s : List Bool) : ℕ :=
  firstIdx (fun t => admS F G D ph Nr Nc M z s t = true) (Nr * Nc)

variable {G D} {Z S : List Bool → List Bool} {Nr Nc M T : List Bool → ℕ}

/-- The code width is a polynomial-time number. -/
theorem entW_unary (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) :
    UnaryFn fun q => entW F G D (Z q) :=
  ((termOff_unary (F := F) hZ (hG.comp hZ) (hD.comp hZ)).add
    ((hD.comp hZ).mul (F.w_unary.comp hZ))).of_eq fun _ => rfl

/-- Reading a stored entry is polynomial-time. -/
theorem entBlk_FP (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hT : UnaryFn T) : (fun q => entBlk F G D (Z q) (S q) (T q)) ∈ FP :=
  blockOf_mem_FP ((entW_unary F hG hD hZ).add (UnaryFn.const 1)) hS hT

/-- Reading the code of a stored entry is polynomial-time. -/
theorem entCode_FP (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hT : UnaryFn T) : (fun q => entCode F G D (Z q) (S q) (T q)) ∈ FP :=
  mem_FP_of_eq (drop_mem_FP (entBlk_FP F hG hD hZ hS hT) (UnaryFn.const 1)) fun _ => by
    simp [entCode]

/-- Reading the pivot flag of a stored entry is polynomial-time. -/
theorem entFlag_FP (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hT : UnaryFn T) : (fun q => [entFlag F G D (Z q) (S q) (T q)]) ∈ FP :=
  mem_FP_of_eq (getBit_mem_FP (entBlk_FP F hG hD hZ hS hT) (UnaryFn.const 0)) fun q => by
    simp only [entFlag]
    cases entBlk F G D (Z q) (S q) (T q) <;> rfl

/-- Lifting a context function to a loop body `pair q (1^j)`. -/
theorem lift_FP {X : List Bool → List Bool} (hX : X ∈ FP) : (fun y => X (pairFst y)) ∈ FP :=
  mem_FP_comp pairFst_mem_FP hX

/-- The pivot-row test is polynomial-time. -/
theorem rowPivS_FP (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hNc : UnaryFn Nc) (hR : UnaryFn T) :
    (fun q => [rowPivS F G D (Nc q) (Z q) (S q) (T q)]) ∈ FP := by
  have hf := entFlag_FP F hG hD (lift_FP hZ) (lift_FP hS)
    (((hR.comp pairFst_mem_FP).mul (hNc.comp pairFst_mem_FP)).add UnaryFn.idx)
  exact (fpPred_exists_bool (g := fun q c => entFlag F G D (Z q) (S q) (T q * Nc q + c))
    hNc hf).flag_mem_FP

/-- The pivot-column test is polynomial-time. -/
theorem colPivS_FP (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hNr : UnaryFn Nr) (hNc : UnaryFn Nc) (hC : UnaryFn T) :
    (fun q => [colPivS F G D (Nr q) (Nc q) (Z q) (S q) (T q)]) ∈ FP := by
  have hf := entFlag_FP F hG hD (lift_FP hZ) (lift_FP hS)
    ((UnaryFn.idx.mul (hNc.comp pairFst_mem_FP)).add (hC.comp pairFst_mem_FP))
  exact (fpPred_exists_bool (g := fun q r => entFlag F G D (Z q) (S q) (r * Nc q + T q))
    hNr hf).flag_mem_FP

/-- The allowed-position test is polynomial-time. -/
theorem allowS_FP {Ph : List Bool → Bool} (hPh : (fun q => [Ph q]) ∈ FP)
    {R C : List Bool → ℕ} (hM : UnaryFn M) (hR : UnaryFn R) (hC : UnaryFn C) :
    (fun q => [allowS (Ph q) (M q) (R q) (C q)]) ∈ FP := by
  have h1 := ((FPPred.le hM hR).and (FPPred.le hM hC)).flag_mem_FP
  have h2 := ((FPPred.lt hR hM).and (FPPred.lt hC hM)).flag_mem_FP
  exact mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.of_flag hPh) h1 h2) fun q => by
    unfold allowS; split_ifs <;> rfl

/-- The admissibility test on codes is polynomial-time. -/
theorem admS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Ph : List Bool → Bool}
    (hPh : (fun q => [Ph q]) ∈ FP) (hZ : Z ∈ FP) (hS : S ∈ FP) (hNr : UnaryFn Nr)
    (hNc : UnaryFn Nc) (hM : UnaryFn M) (hT : UnaryFn T) :
    FPPred fun q => admS F G D (Ph q) (Nr q) (Nc q) (M q) (Z q) (S q) (T q) = true := by
  have hr := hT.div hNc
  have hc := hT.mod hNc
  refine ((((FPPred.of_flag (rowPivS_FP F hG hD hZ hS hNc hr)).not.and
    (FPPred.of_flag (colPivS_FP F hG hD hZ hS hNr hNc hc)).not).and
    (FPPred.of_flag (allowS_FP hPh hM hr hc))).and
    (FPPred.of_flag (canonZeroS_FP (F := F) hZ (entCode_FP F hG hD hZ hS hT) (hG.comp hZ)
      (hD.comp hZ))).not).of_iff fun q => ?_
  simp only [admS, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true]

/-- The pivot search on codes is a polynomial-time number. -/
theorem pivS_unary (hG : UnaryFn G) (hD : UnaryFn D) {Ph : List Bool → Bool}
    (hPh : (fun q => [Ph q]) ∈ FP) (hZ : Z ∈ FP) (hS : S ∈ FP) (hNr : UnaryFn Nr)
    (hNc : UnaryFn Nc) (hM : UnaryFn M) :
    UnaryFn fun q => pivS F G D (Ph q) (Nr q) (Nc q) (M q) (Z q) (S q) :=
  UnaryFn.firstIdx_of_iff (hNr.mul hNc)
    (admS_FP F hG hD (Ph := fun y => Ph (pairFst y)) (mem_FP_comp pairFst_mem_FP hPh)
      (lift_FP hZ) (lift_FP hS) (hNr.comp pairFst_mem_FP) (hNc.comp pairFst_mem_FP)
      (hM.comp pairFst_mem_FP) UnaryFn.idx) fun q j _ => by
    rw [pairFst_pair, pairSnd_pair, List.length_replicate]

end Store

namespace CanonOps

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- The Schur complement entry `x_t - x_{i p₂} x_p⁻¹ x_{p₁ j}` on codes, `t = (i, j)`. -/
def schurS (Nc : ℕ) (z s : List Bool) (p t : ℕ) : List Bool :=
  O.subS z (entCode F G D z s t) (O.mulS z (O.mulS z (entCode F G D z s (t / Nc * Nc + p % Nc))
    (O.invS z (entCode F G D z s p))) (entCode F G D z s (p / Nc * Nc + t % Nc)))

/-- Entry `t` after a step at the pivot `p`. -/
def newEnt (Nr Nc : ℕ) (z s : List Bool) (p t : ℕ) : List Bool :=
  if t = p then true :: entCode F G D z s t
  else if t / Nc ≠ p / Nc ∧ t % Nc ≠ p % Nc ∧ rowPivS F G D Nc z s (t / Nc) = false ∧
      colPivS F G D Nr Nc z s (t % Nc) = false then
    false :: fitTo (entW F G D z) (O.schurS Nc z s p t)
  else entBlk F G D z s t

/-- **One elimination step on codes.** -/
def stepS (ph : Bool) (Nr Nc M : ℕ) (z s : List Bool) : List Bool :=
  if pivS F G D ph Nr Nc M z s < Nr * Nc then
    (List.range (Nr * Nc)).flatMap (O.newEnt Nr Nc z s (pivS F G D ph Nr Nc M z s))
  else s

/-- **One phase of elimination on codes**: `Nr + 1` steps. -/
def runS (ph : Bool) (Nr Nc M : ℕ) (z s : List Bool) : List Bool :=
  loopN (fun _ => O.stepS ph Nr Nc M z) (Nr + 1) s

/-! ### Length -/

/-- A new stored entry has the fixed width. -/
theorem length_newEnt (Nr Nc : ℕ) (z s : List Bool) (p t : ℕ) :
    (O.newEnt Nr Nc z s p t).length = entW F G D z + 1 := by
  unfold newEnt entCode entBlk
  split_ifs <;> simp

/-- A step on codes keeps the length of the stored matrix. -/
theorem length_stepS (ph : Bool) (Nr Nc M : ℕ) (z : List Bool) {s : List Bool}
    (hs : s.length = Nr * Nc * (entW F G D z + 1)) :
    (O.stepS ph Nr Nc M z s).length = Nr * Nc * (entW F G D z + 1) := by
  unfold stepS
  split_ifs
  · exact length_flatMap_range_const _ _ _ fun _ => O.length_newEnt _ _ _ _ _ _
  · exact hs

/-! ### Polynomial time -/

variable {Z S : List Bool → List Bool} {Nr Nc M T : List Bool → ℕ}

/-- The Schur complement entry on codes is polynomial-time. -/
theorem schurS_FP (hG : UnaryFn G) (hD : UnaryFn D) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hNc : UnaryFn Nc) {P : List Bool → ℕ} (hP : UnaryFn P) (hT : UnaryFn T) :
    (fun q => O.schurS (Nc q) (Z q) (S q) (P q) (T q)) ∈ FP := by
  have hcd := fun {I : List Bool → ℕ} (hI : UnaryFn I) => entCode_FP F hG hD hZ hS hI
  exact O.subS_FP hG hD hZ (hcd hT) (O.mulS_FP hZ (O.mulS_FP hZ
    (hcd (((hT.div hNc).mul hNc).add (hP.mod hNc))) (O.invS_FP hZ (hcd hP)))
    (hcd (((hP.div hNc).mul hNc).add (hT.mod hNc))))

/-- One elimination step on codes is polynomial-time. -/
theorem stepS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Ph : List Bool → Bool}
    (hPh : (fun q => [Ph q]) ∈ FP) (hZ : Z ∈ FP) (hS : S ∈ FP) (hNr : UnaryFn Nr)
    (hNc : UnaryFn Nc) (hM : UnaryFn M) :
    (fun q => O.stepS (Ph q) (Nr q) (Nc q) (M q) (Z q) (S q)) ∈ FP := by
  have hp := pivS_unary F hG hD hPh hZ hS hNr hNc hM
  have hZ' := lift_FP hZ
  have hS' := lift_FP hS
  have hNr' := hNr.comp pairFst_mem_FP
  have hNc' := hNc.comp pairFst_mem_FP
  have hp' := hp.comp pairFst_mem_FP
  have ht := UnaryFn.idx
  have hnew : (fun y => O.newEnt (Nr (pairFst y)) (Nc (pairFst y)) (Z (pairFst y))
      (S (pairFst y)) (pivS F G D (Ph (pairFst y)) (Nr (pairFst y)) (Nc (pairFst y))
        (M (pairFst y)) (Z (pairFst y)) (S (pairFst y))) (pairSnd y).length) ∈ FP := by
    unfold newEnt
    refine FPPred.ite_mem_FP (FPPred.eq ht hp')
      (mem_FP_comp (entCode_FP F hG hD hZ' hS' ht) (Cobham.cons_mem_FP true))
      (FPPred.ite_mem_FP ?_ (mem_FP_comp (fitTo_mem_FP (entW_unary F hG hD hZ')
        (O.schurS_FP hG hD hZ' hS' hNc' hp' ht)) (Cobham.cons_mem_FP false))
        (entBlk_FP F hG hD hZ' hS' ht))
    exact (((FPPred.eq (ht.div hNc') (hp'.div hNc')).not.and
      (FPPred.eq (ht.mod hNc') (hp'.mod hNc')).not).and
      ((FPPred.of_flag (rowPivS_FP F hG hD hZ' hS' hNc' (ht.div hNc'))).not.and
        (FPPred.of_flag (colPivS_FP F hG hD hZ' hS' hNr' hNc' (ht.mod hNc'))).not)).of_iff
      fun y => by simp only [ne_eq, Bool.not_eq_true, and_assoc]
  unfold stepS
  exact FPPred.ite_mem_FP (FPPred.lt hp (hNr.mul hNc)) (flatMap_range_mem_FP' (hNr.mul hNc) hnew)
    hS

/-- **One phase of elimination on codes is polynomial-time**, on states of the length of a
stored matrix. -/
theorem runS_FP (hG : UnaryFn G) (hD : UnaryFn D) {Ph : List Bool → Bool}
    (hPh : (fun q => [Ph q]) ∈ FP) (hZ : Z ∈ FP) (hS : S ∈ FP) (hNr : UnaryFn Nr)
    (hNc : UnaryFn Nc) (hM : UnaryFn M)
    (hlen : ∀ q, (S q).length = Nr q * Nc q * (entW F G D (Z q) + 1)) :
    (fun q => O.runS (Ph q) (Nr q) (Nc q) (M q) (Z q) (S q)) ∈ FP := by
  have h2 : (fun y => pairFst (pairFst y)) ∈ FP := ctx₂_mem_FP
  exact loopN_mem_FP (step := fun q _ s => O.stepS (Ph q) (Nr q) (Nc q) (M q) (Z q) s)
    (O.stepS_FP hG hD (mem_FP_comp h2 hPh) (mem_FP_comp h2 hZ)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (hNr.comp h2) (hNc.comp h2) (hM.comp h2))
    hS (hNr.add (UnaryFn.const 1)) ((hNr.mul hNc).mul ((entW_unary F hG hD hZ).add
      (UnaryFn.const 1))) (fun q _ _ hs => O.length_stepS _ _ _ _ _ hs) hlen

end CanonOps

end SkewFP

end Counting
