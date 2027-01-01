module

public import SchubertCounting.Paper.CountingSkewSystemsOps
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP
public import SchubertCounting.FPLinearAlgebra.ZModCode

/-!
# Codes of linear representations over a coded field

Elements of `𝔻_K` are handled through linear representations `(α, M, β)` of their word
coefficients, in full canonical form. Over a field `K` with a polynomial-time code
(`FPLinearAlgebra.FieldCode`) and `g` generators, a representation of dimension `d ≤ D` is
written with a fixed width depending only on `D` and `g`: the dimension in unary, the state words
(full canonical form only), then `α`, the `2g` matrices `M_ℓ` and `β`, all padded by zero to
size `D` (`Counting.SkewFP.canonCode`, `Counting.SkewFP.repCode`). The signed letters are
numbered `U_i ↦ 2i`, `U_i⁻¹ ↦ 2i + 1`, the order of the alphabet of the Magnus order.

The zero test of the full canonical form (no nonzero terminal entry) is a polynomial-time test
on codes
(`Counting.SkewFP.canonZeroS_eq`, `Counting.SkewFP.canonZeroS_FP`).
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity

/-! ### Letters and padding -/

/-- The index of a signed letter: `U_i ↦ 2i`, `U_i⁻¹ ↦ 2i + 1`. -/
def letIdx {g : ℕ} (ℓ : Fin g × Bool) : ℕ := 2 * (ℓ.1 : ℕ) + if ℓ.2 then 0 else 1

/-- The index of a signed letter is below `2g`. -/
theorem letIdx_lt {g : ℕ} (ℓ : Fin g × Bool) : letIdx ℓ < 2 * g := by
  have := ℓ.1.2
  unfold letIdx; split_ifs <;> omega

/-- The signed letter of an index `l < 2g`. -/
def letOf {g : ℕ} (l : ℕ) (hl : l < 2 * g) : Fin g × Bool :=
  (⟨l / 2, by omega⟩, decide (l % 2 = 0))

/-- The signed letter of the index of a signed letter is that letter. -/
theorem letOf_letIdx {g : ℕ} (ℓ : Fin g × Bool) : letOf (letIdx ℓ) (letIdx_lt ℓ) = ℓ := by
  obtain ⟨i, b⟩ := ℓ
  cases b <;> simp [letOf, letIdx, Fin.ext_iff]
  omega

section Pad

variable {K : Type*} [Zero K]

/-- A vector on `Fin d` extended by zero to `ℕ`. -/
def padVec {d : ℕ} (v : Fin d → K) : ℕ → K := fun t => if h : t < d then v ⟨t, h⟩ else 0

/-- A square matrix on `Fin d` extended by zero to `ℕ × ℕ`. -/
def padMat {d : ℕ} (M : Matrix (Fin d) (Fin d) K) : ℕ → ℕ → K :=
  fun i j => if h : i < d ∧ j < d then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The transition matrices indexed by letter indices, extended by zero. -/
def padTrans {g d : ℕ} (M : Fin g × Bool → Matrix (Fin d) (Fin d) K) (l : ℕ) : ℕ → ℕ → K :=
  if h : l < 2 * g then padMat (M (letOf l h)) else fun _ _ => 0

end Pad

/-- State words on `Fin d` extended by the empty word. -/
def padWord {g d : ℕ} (w : Fin d → List (Fin g × Bool)) (i : ℕ) : List (Fin g × Bool) :=
  if h : i < d then w ⟨i, h⟩ else []

/-- The code of a word of length at most `D`: `D` slots, a slot holding `0` (empty) or the
letter index plus one, in unary of width `2g + 1`. -/
def wordCode (g D : ℕ) (w : List (Fin g × Bool)) : List Bool :=
  (List.range D).flatMap fun t => ucode (2 * g + 1) (w[t]?.elim 0 fun ℓ => letIdx ℓ + 1)

/-- The length of the code of the state words. -/
theorem length_wordCode (g D : ℕ) (w : List (Fin g × Bool)) :
    (wordCode g D w).length = D * (2 * g + 1) :=
  length_flatMap_range_const _ _ _ fun t => length_ucode (by
    cases w[t]? with
    | none => simp
    | some ℓ => have := letIdx_lt ℓ; simp; omega)

/-! ### Codes -/

variable (F : FieldCode)

/-- The code of `2g` matrices `M l` on the square `D × D`, one after the other, row by row:
entry `(i, j)` of `M l` is block `l D² + i D + j`. -/
def transCode (z : List Bool) (g D : ℕ) (M : ℕ → ℕ → ℕ → F.K z) : List Bool :=
  (List.range (2 * g * (D * D))).flatMap fun u =>
    F.enc z (M (u / (D * D)) (u % (D * D) / D) (u % (D * D) % D))

/-- The length of the code of the transition matrices. -/
theorem length_transCode (z : List Bool) (g D : ℕ) (M : ℕ → ℕ → ℕ → F.K z) :
    (transCode F z g D M).length = 2 * g * (D * D) * F.w z :=
  length_flatMap_range_const _ _ _ fun _ => F.length_enc _ _

/-- **The code of a full canonical form** of dimension at most `D`: dimension, state words,
`α`, the `M_ℓ`, `β`. -/
def canonCode (z : List Bool) (g D : ℕ) (X : CanonData (Fin g × Bool) (F.K z)) : List Bool :=
  ucode (D + 1) X.dim ++ ((List.range D).flatMap fun i => wordCode g D (padWord X.words i)) ++
    F.vecEnc z (padVec X.rep.start) D ++ transCode F z g D (padTrans X.rep.trans) ++
    F.vecEnc z (padVec X.rep.term) D

/-- **The code of a linear representation** of dimension at most `R`: dimension, `α`, the
`M_ℓ`, `β`. -/
def repCode (z : List Bool) (g R : ℕ) {d : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d)) :
    List Bool :=
  ucode (R + 1) d ++ F.vecEnc z (padVec Rp.start) R ++ transCode F z g R (padTrans Rp.trans) ++
    F.vecEnc z (padVec Rp.term) R

/-- The position of `α` in a code of a full canonical form. -/
def startOff (g D : ℕ) : ℕ := (D + 1) + D * (D * (2 * g + 1))

/-- The position of the transition matrices in a code of a full canonical form. -/
def transOff (z : List Bool) (g D : ℕ) : ℕ := startOff g D + D * F.w z

/-- The position of `β` in a code of a full canonical form. -/
def termOff (z : List Bool) (g D : ℕ) : ℕ := transOff F z g D + 2 * g * (D * D) * F.w z

/-- The width of the code of a full canonical form. -/
def canonW (z : List Bool) (g D : ℕ) : ℕ := termOff F z g D + D * F.w z

variable {F}

/-- The code of a full canonical form of dimension at most `D` has the fixed width. -/
theorem length_canonCode {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) : (canonCode F z g D X).length = canonW F z g D := by
  simp only [canonCode, List.length_append, length_ucode (Nat.le_succ_of_le h),
    F.length_vecEnc, length_transCode,
    length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _, canonW, termOff, transOff,
    startOff]

/-- A unary code followed by anything: the leading run of ones. -/
theorem takeWhile_replicate_false (x : ℕ) (t : List Bool) :
    (List.replicate x true ++ false :: t).takeWhile id = List.replicate x true := by
  induction x with
  | zero => simp
  | succ x ih => simp [List.replicate_succ, ih]

/-- The value of a unary code with at least one zero, followed by anything. -/
theorem uval_ucode_append {p x : ℕ} (h : x < p) (r : List Bool) : uval (ucode p x ++ r) = x := by
  have e : ucode p x ++ r =
      List.replicate x true ++ false :: (List.replicate (p - x - 1) false ++ r) := by
    unfold ucode
    rw [show p - x = (p - x - 1) + 1 by omega, List.replicate_succ]
    simp
  rw [uval, e, takeWhile_replicate_false, List.length_replicate]

/-- The dimension stored in a code. -/
theorem uval_canonCode {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) : uval (canonCode F z g D X) = X.dim := by
  unfold canonCode
  simp only [List.append_assoc]
  exact uval_ucode_append (by omega) _

/-- The dimension stored in a code of a representation. -/
theorem uval_repCode {z : List Bool} {g R d : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))
    (h : d ≤ R) : uval (repCode F z g R Rp) = d := by
  unfold repCode
  simp only [List.append_assoc]
  exact uval_ucode_append (by omega) _

/-- The part of a code from `β` on. -/
theorem drop_termOff {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) :
    (canonCode F z g D X).drop (termOff F z g D) = F.vecEnc z (padVec X.rep.term) D := by
  unfold canonCode
  refine List.drop_left' ?_
  simp only [List.length_append, length_ucode (Nat.le_succ_of_le h), F.length_vecEnc,
    length_transCode, length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _, termOff,
    transOff, startOff]

/-! ### Reading entries -/

/-- Dropping past two leading blocks of known lengths. -/
theorem drop_append_two {a b c : List Bool} {n : ℕ} (h : n = a.length + b.length) :
    (a ++ (b ++ c)).drop n = c := by
  rw [← List.append_assoc]; exact List.drop_left' (by simp [h])

variable (F) in
/-- Entry `t` (a field code) of the part of a code starting at `off`. -/
def entAt (z s : List Bool) (off t : ℕ) : List Bool := blockOf (F.w z) (s.drop off) t

/-- Reading entry `t` of a vector code. -/
theorem entAt_vecEnc {z : List Bool} {x : ℕ → F.K z} {n t : ℕ} (rest : List Bool)
    (ht : t < n) : blockOf (F.w z) (F.vecEnc z x n ++ rest) t = F.enc z (x t) := by
  rw [blockOf_append_of_le _ _ _ _ (by rw [F.length_vecEnc]; exact Nat.mul_le_mul_right _ ht),
    F.blockOf_vecEnc z _ ht]

/-- Reading `α` from a code. -/
theorem entAt_start {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) {t : ℕ} (ht : t < D) :
    entAt F z (canonCode F z g D X) (startOff g D) t = F.enc z (padVec X.rep.start t) := by
  unfold entAt canonCode
  simp only [List.append_assoc]
  rw [drop_append_two (by rw [length_ucode (Nat.le_succ_of_le h),
    length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _, startOff])]
  exact entAt_vecEnc _ ht

/-- Reading `β` from a code. -/
theorem entAt_term {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) {t : ℕ} (ht : t < D) :
    entAt F z (canonCode F z g D X) (termOff F z g D) t = F.enc z (padVec X.rep.term t) := by
  unfold entAt
  rw [drop_termOff X h, F.blockOf_vecEnc z _ ht]

/-- Reading the transition matrices from a code, at the flat index `u`. -/
theorem entAt_trans {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) {u : ℕ} (hu : u < 2 * g * (D * D)) :
    entAt F z (canonCode F z g D X) (transOff F z g D) u =
      F.enc z (padTrans X.rep.trans (u / (D * D)) (u % (D * D) / D) (u % (D * D) % D)) := by
  have e : canonCode F z g D X = (ucode (D + 1) X.dim ++
      ((List.range D).flatMap fun i => wordCode g D (padWord X.words i)) ++
      F.vecEnc z (padVec X.rep.start) D) ++
      (transCode F z g D (padTrans X.rep.trans) ++ F.vecEnc z (padVec X.rep.term) D) := by
    simp only [canonCode, List.append_assoc]
  unfold entAt
  rw [e, List.drop_left' (by
      rw [List.length_append, List.length_append, length_ucode (Nat.le_succ_of_le h),
        length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _, F.length_vecEnc,
        transOff, startOff]),
    blockOf_append_of_le _ _ _ _ (by
      rw [length_transCode]; exact Nat.mul_le_mul_right _ hu),
    transCode, blockOf_flatMap (fun _ => F.length_enc _ _) _ _ hu]

/-- The flat index of entry `(i, j)` of matrix `l`. -/
theorem flat_div_mod {D l i j : ℕ} (hi : i < D) (hj : j < D) :
    (l * (D * D) + (i * D + j)) / (D * D) = l ∧
      (l * (D * D) + (i * D + j)) % (D * D) / D = i ∧
      (l * (D * D) + (i * D + j)) % (D * D) % D = j := by
  have hij : i * D + j < D * D := by nlinarith
  obtain ⟨h1, h2⟩ := FieldCode.div_mod_pos (a := l) hij
  obtain ⟨h3, h4⟩ := FieldCode.div_mod_pos (a := i) hj
  rw [h2, h3, h4]
  exact ⟨h1, rfl, rfl⟩

/-! ### The zero test -/

variable (F)

/-- **The zero test on codes**: every terminal entry is zero. -/
def canonZeroS (z : List Bool) (g D : ℕ) (s : List Bool) : Bool :=
  decide (∀ t < D, F.isZero z (blockOf (F.w z) (s.drop (termOff F z g D)) t) = true)

variable {F}

/-- The zero test of the full canonical form is the test that the terminal column vanishes. -/
theorem canonIsZero_eq_decide {z : List Bool} {g : ℕ} (X : CanonData (Fin g × Bool) (F.K z)) :
    canonIsZero X = decide (∀ j, X.rep.term j = 0) := by
  unfold canonIsZero firstTerm
  split_ifs with hex
  · obtain ⟨j, hj⟩ := hex
    simp only [Option.isNone_some, Bool.false_eq, decide_eq_false_iff_not, not_forall]
    exact ⟨j, hj⟩
  · push Not at hex
    simp [hex]

/-- **The zero test on codes computes the zero test of the full canonical form.** -/
theorem canonZeroS_eq {z : List Bool} {g D : ℕ} (X : CanonData (Fin g × Bool) (F.K z))
    (h : X.dim ≤ D) : canonZeroS F z g D (canonCode F z g D X) = canonIsZero X := by
  rw [canonIsZero_eq_decide, canonZeroS, drop_termOff X h]
  refine decide_eq_decide.2 ⟨fun H j => ?_, fun H t ht => ?_⟩
  · have := H j (by omega)
    rw [F.blockOf_vecEnc z _ (by omega), F.isZero_enc_iff] at this
    simpa [padVec, j.2] using this
  · rw [F.blockOf_vecEnc z _ ht, F.isZero_enc_iff]
    unfold padVec
    split_ifs <;> simp [H]

/-- The position of `β` is a polynomial-time number. -/
theorem termOff_unary {Z : List Bool → List Bool} {G Dd : List Bool → ℕ} (hZ : Z ∈ FP)
    (hG : UnaryFn G) (hD : UnaryFn Dd) : UnaryFn fun q => termOff F (Z q) (G q) (Dd q) := by
  have hw := F.w_unary.comp hZ
  have h2g : UnaryFn fun q => 2 * G q := (UnaryFn.const 2).mul hG
  exact ((((hD.add (UnaryFn.const 1)).add (hD.mul (hD.mul (h2g.add (UnaryFn.const 1))))).add
    (hD.mul hw)).add
    ((h2g.mul (hD.mul hD)).mul hw)).of_eq fun _ => rfl

/-- **The zero test on codes is polynomial-time.** -/
theorem canonZeroS_FP {Z S : List Bool → List Bool} {G Dd : List Bool → ℕ} (hZ : Z ∈ FP)
    (hS : S ∈ FP) (hG : UnaryFn G) (hD : UnaryFn Dd) :
    (fun q => [canonZeroS F (Z q) (G q) (Dd q) (S q)]) ∈ FP := by
  have h1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hoff := (termOff_unary (F := F) hZ hG hD).comp pairFst_mem_FP
  have hz := F.isZero_FP h1 (blockOf_mem_FP (F.w_unary.comp h1)
    (drop_mem_FP (mem_FP_comp pairFst_mem_FP hS) hoff) UnaryFn.idx)
  exact (fpPred_forall_bool hD hz).flag_mem_FP

end SkewFP

end Counting
