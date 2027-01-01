module

public import SchubertCounting.Paper.CountingFPCanonWord
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith

/-!
# Reached rows on codes of representations

A linear representation `(α, M, β)` of dimension `d ≤ R` is given by its code at width `R`
(`Counting.SkewFP.repCode`); padded by zero it is a representation of dimension `R` with the same
function (`Counting.CanonFP.padRep`, `Counting.CanonFP.padRep_eval`). The full canonical form
compares the reached rows `α M_w` of candidate words `w`; on codes the row of a
word code is computed letter by letter (`Counting.CanonFP.rowS`, `Counting.CanonFP.rowS_wordCode`),
in polynomial time (`Counting.CanonFP.rowS_FP`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix

/-! ### Padding a representation -/

section Pad

variable {K : Type*} [Field K] {g d R : ℕ}

/-- A sum against a vector padded by zero. -/
theorem sum_padVec_mul (hdR : d ≤ R) (u : Fin d → K) (h : ℕ → K) :
    ∑ i : Fin R, padVec u i * h i = ∑ i : Fin d, u i * h i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => padVec u i * h i) R,
    ← Finset.sum_subset (Finset.range_mono hdR) (fun x _ hx => by
      simp only [Finset.mem_range, not_lt] at hx
      simp [padVec, show ¬ x < d by omega]),
    ← Fin.sum_univ_eq_sum_range (fun i => padVec u i * h i) d]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [padVec, i.2]

/-- **A representation padded by zero** to dimension `R`. -/
def padRep (R : ℕ) (Rp : LinRep K (Fin g × Bool) (Fin d)) : LinRep K (Fin g × Bool) (Fin R) where
  start i := padVec Rp.start i
  trans ℓ i j := padMat (Rp.trans ℓ) i j
  term j := padVec Rp.term j

/-- A padded row times a padded transition. -/
theorem padVec_vecMul_trans (hdR : d ≤ R) (Rp : LinRep K (Fin g × Bool) (Fin d))
    (u : Fin d → K) (ℓ : Fin g × Bool) :
    (fun i : Fin R => padVec u i) ᵥ* (padRep R Rp).trans ℓ =
      fun j : Fin R => padVec (u ᵥ* Rp.trans ℓ) j := by
  funext j
  simp only [vecMul, dotProduct, padRep]
  rw [sum_padVec_mul hdR u (fun i => padMat (Rp.trans ℓ) i j)]
  by_cases hj : (j : ℕ) < d
  · simp [padVec, padMat, hj, vecMul, dotProduct]
  · simp [padVec, padMat, hj]

/-- A padded row times a padded product along a word. -/
theorem padVec_vecMul_mat (hdR : d ≤ R) (Rp : LinRep K (Fin g × Bool) (Fin d))
    (w : List (Fin g × Bool)) : ∀ u : Fin d → K,
    (fun i : Fin R => padVec u i) ᵥ* (padRep R Rp).mat w =
      fun j : Fin R => padVec (u ᵥ* Rp.mat w) j := by
  induction w with
  | nil => intro u; simp
  | cons ℓ w ih =>
    intro u
    rw [LinRep.mat_cons, ← vecMul_vecMul, padVec_vecMul_trans hdR, ih, LinRep.mat_cons,
      vecMul_vecMul]

/-- **Padding keeps the represented function.** -/
theorem padRep_eval (hdR : d ≤ R) (Rp : LinRep K (Fin g × Bool) (Fin d))
    (w : List (Fin g × Bool)) : (padRep R Rp).eval w = Rp.eval w := by
  rw [LinRep.eval, LinRep.eval, dotProduct_mulVec, dotProduct_mulVec]
  change ((fun i : Fin R => padVec Rp.start i) ᵥ* (padRep R Rp).mat w) ⬝ᵥ
    (fun j : Fin R => padVec Rp.term j) = _
  rw [padVec_vecMul_mat hdR, dotProduct, sum_padVec_mul hdR]
  simp [dotProduct, padVec]

/-- The padded transitions read through letter indices. -/
theorem padTrans_letIdx (Rp : LinRep K (Fin g × Bool) (Fin d)) (ℓ : Fin g × Bool) (i j : Fin R) :
    padTrans Rp.trans (letIdx ℓ) i j = (padRep R Rp).trans ℓ i j := by
  simp [padTrans, letIdx_lt ℓ, letOf_letIdx, padRep]

/-- The padded terminal column read at an index. -/
theorem padVec_padRep_term (Rp : LinRep K (Fin g × Bool) (Fin d)) {j : ℕ} (hj : j < R) :
    padVec (padRep R Rp).term j = padVec Rp.term j := by
  simp [padVec, padRep, hj]

end Pad

/-! ### Reading a representation code -/

variable (F : FieldCode)

/-- The position of the transition matrices in a representation code. -/
def rTransOff (z : List Bool) (R : ℕ) : ℕ := R + 1 + R * F.w z

/-- The position of `β` in a representation code. -/
def rTermOff (z : List Bool) (g R : ℕ) : ℕ := rTransOff F z R + 2 * g * (R * R) * F.w z

/-- Entry `i` of `α` in a representation code. -/
def stE (z s : List Bool) (R i : ℕ) : List Bool := blockOf (F.w z) (s.drop (R + 1)) i

/-- Entry `(i, j)` of the matrix of the letter of index `l` in a representation code. -/
def trE (z s : List Bool) (R l i j : ℕ) : List Bool :=
  blockOf (F.w z) (s.drop (rTransOff F z R)) (l * (R * R) + (i * R + j))

/-- Entry `j` of `β` in a representation code. -/
def tmE (z s : List Bool) (g R j : ℕ) : List Bool :=
  blockOf (F.w z) (s.drop (rTermOff F z g R)) j

variable {F}

section Read

variable {z : List Bool} {g R d : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))

/-- Reading `α` from a representation code. -/
theorem stE_repCode (hd : d ≤ R) {i : ℕ} (hi : i < R) :
    stE F z (repCode F z g R Rp) R i = F.enc z (padVec Rp.start i) := by
  unfold stE repCode
  simp only [List.append_assoc]
  rw [List.drop_left' (length_ucode (by omega))]
  exact entAt_vecEnc _ hi

/-- Reading the transition matrices from a representation code. -/
theorem trE_repCode (hd : d ≤ R) {l i j : ℕ} (hl : l < 2 * g) (hi : i < R) (hj : j < R) :
    trE F z (repCode F z g R Rp) R l i j = F.enc z (padTrans Rp.trans l i j) := by
  have e : repCode F z g R Rp = (ucode (R + 1) d ++ F.vecEnc z (padVec Rp.start) R) ++
      (transCode F z g R (padTrans Rp.trans) ++ F.vecEnc z (padVec Rp.term) R) := by
    simp only [repCode, List.append_assoc]
  have hu := flat_lt hl hi hj
  unfold trE
  rw [e, List.drop_left' (by
      rw [List.length_append, length_ucode (by omega), F.length_vecEnc]; rfl),
    blockOf_append_of_le _ _ _ _ (by rw [length_transCode]; exact Nat.mul_le_mul_right _ hu),
    transCode, blockOf_flatMap (fun _ => F.length_enc _ _) _ _ hu]
  obtain ⟨h1, h2, h3⟩ := flat_div_mod (l := l) hi hj
  rw [h1, h2, h3]

/-- Reading `β` from a representation code. -/
theorem tmE_repCode (hd : d ≤ R) {j : ℕ} (hj : j < R) :
    tmE F z (repCode F z g R Rp) g R j = F.enc z (padVec Rp.term j) := by
  unfold tmE repCode
  rw [List.drop_left' (by
      simp only [List.length_append, length_ucode (by omega : d ≤ R + 1), F.length_vecEnc,
        length_transCode]
      rfl), F.blockOf_vecEnc z _ hj]

/-- Reading a letter matrix of the padded representation. -/
theorem trE_repCode_letter (hd : d ≤ R) (ℓ : Fin g × Bool) {i j : ℕ} (hi : i < R)
    (hj : j < R) : trE F z (repCode F z g R Rp) R (letIdx ℓ) i j =
      F.enc z ((padRep R Rp).trans ℓ ⟨i, hi⟩ ⟨j, hj⟩) := by
  rw [trE_repCode Rp hd (letIdx_lt ℓ) hi hj]
  exact congrArg _ (padTrans_letIdx Rp ℓ ⟨i, hi⟩ ⟨j, hj⟩)

end Read

/-! ### Reached rows -/

variable (F)

/-- A row code times the matrix of the letter of index `l` of a representation code. -/
def vmTrS (z s a : List Bool) (R l : ℕ) : List Bool :=
  (List.range R).flatMap fun j =>
    F.sumC z (fun k => F.mul z (blockOf (F.w z) a k) (trE F z s R l k j)) R

/-- The code of `α` read from a representation code. -/
def rowInit (z s : List Bool) (R : ℕ) : List Bool := (List.range R).flatMap (stE F z s R)

/-- Step `t` of the reached row of a word code: multiply by the letter in slot `t`. -/
def rowStep (z s : List Bool) (g R : ℕ) (c : List Bool) (t : ℕ) (a : List Bool) : List Bool :=
  if slotS g c t = 0 then a else vmTrS F z s a R (slotS g c t - 1)

/-- **The reached row `α M_w` of a word code** `c` (with `D` slots). -/
def rowS (z s : List Bool) (g R D : ℕ) (c : List Bool) : List Bool :=
  loopN (rowStep F z s g R c) D (rowInit F z s R)

variable {F}

section RowSpec

variable {z : List Bool} {g R d : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))

/-- A row code times a letter matrix computes the product. -/
theorem vmTrS_enc (hd : d ≤ R) (a : Fin R → F.K z) (ℓ : Fin g × Bool) :
    vmTrS F z (repCode F z g R Rp) (F.vecEnc z (padVec a) R) R (letIdx ℓ) =
      F.vecEnc z (padVec (a ᵥ* (padRep R Rp).trans ℓ)) R := by
  unfold vmTrS
  conv_rhs => unfold FieldCode.vecEnc
  refine List.flatMap_congr fun j hj => ?_
  have hjR := List.mem_range.1 hj
  rw [F.sumC_enc z (h := fun k => padVec a k * padMat ((padRep R Rp).trans ℓ) k j) fun k hk => by
    rw [F.blockOf_vecEnc z _ hk, trE_repCode_letter Rp hd ℓ hk hjR, F.mul_enc]
    simp [padMat, hk, hjR]]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => padVec a k * padMat ((padRep R Rp).trans ℓ) k j) R]
  simp [padVec, padMat, hjR, vecMul, dotProduct]

/-- The code of `α` read from a representation code. -/
theorem rowInit_repCode (hd : d ≤ R) :
    rowInit F z (repCode F z g R Rp) R = F.vecEnc z (padVec (padRep R Rp).start) R := by
  unfold rowInit FieldCode.vecEnc
  refine List.flatMap_congr fun i hi => ?_
  have hiR := List.mem_range.1 hi
  rw [stE_repCode Rp hd hiR]
  simp [padRep, padVec, hiR]

/-- **The reached row on codes**: the row `α M_w` of the padded representation. -/
theorem rowS_wordCode (hd : d ≤ R) {D : ℕ} (w : List (Fin g × Bool)) (hw : w.length ≤ D) :
    rowS F z (repCode F z g R Rp) g R D (wordCode g D w) =
      F.vecEnc z (padVec ((padRep R Rp).start ᵥ* (padRep R Rp).mat w)) R := by
  set P := padRep R Rp
  have key : ∀ t ≤ D, loopN (rowStep F z (repCode F z g R Rp) g R (wordCode g D w)) t
      (rowInit F z (repCode F z g R Rp) R) =
        F.vecEnc z (padVec (P.start ᵥ* P.mat (w.take t))) R := by
    intro t
    induction t with
    | zero => intro; simp [loopN, rowInit_repCode Rp hd, P]
    | succ t ih =>
      intro ht
      rw [loopN_succ, ih (by omega), rowStep, slotS_wordCode w (by omega), slotVal]
      rcases Nat.lt_or_ge t w.length with h | h
      · rw [List.getElem?_eq_getElem h]
        simp only [Option.elim_some, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [vmTrS_enc Rp hd, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
          LinRep.mat_append, ← vecMul_vecMul, LinRep.mat_cons, LinRep.mat_nil, mul_one]
      · rw [List.getElem?_eq_none h]
        simp only [Option.elim_none, ↓reduceIte]
        rw [List.take_of_length_le h, List.take_of_length_le (by omega)]
  rw [rowS, key D le_rfl, List.take_of_length_le hw]

end RowSpec

/-! ### Polynomial time -/

variable {Z S C : List Bool → List Bool} {G Rr Dd I J L : List Bool → ℕ}

/-- Reading `α` is polynomial-time. -/
theorem stE_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hR : UnaryFn Rr) (hI : UnaryFn I) :
    (fun q => stE F (Z q) (S q) (Rr q) (I q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) (drop_mem_FP hS (hR.add (UnaryFn.const 1))) hI

/-- The offset of the transitions is a polynomial-time number. -/
theorem rTransOff_unary (hZ : Z ∈ FP) (hR : UnaryFn Rr) :
    UnaryFn fun q => rTransOff F (Z q) (Rr q) :=
  ((hR.add (UnaryFn.const 1)).add (hR.mul (F.w_unary.comp hZ))).of_eq fun _ => rfl

/-- The offset of `β` is a polynomial-time number. -/
theorem rTermOff_unary (hZ : Z ∈ FP) (hG : UnaryFn G) (hR : UnaryFn Rr) :
    UnaryFn fun q => rTermOff F (Z q) (G q) (Rr q) :=
  ((rTransOff_unary hZ hR).add ((((UnaryFn.const 2).mul hG).mul (hR.mul hR)).mul
    (F.w_unary.comp hZ))).of_eq fun _ => rfl

/-- Reading a transition entry is polynomial-time. -/
theorem trE_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hR : UnaryFn Rr) (hL : UnaryFn L) (hI : UnaryFn I)
    (hJ : UnaryFn J) : (fun q => trE F (Z q) (S q) (Rr q) (L q) (I q) (J q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) (drop_mem_FP hS (rTransOff_unary hZ hR))
    ((hL.mul (hR.mul hR)).add ((hI.mul hR).add hJ))

/-- Reading `β` is polynomial-time. -/
theorem tmE_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn Rr) (hJ : UnaryFn J) :
    (fun q => tmE F (Z q) (S q) (G q) (Rr q) (J q)) ∈ FP :=
  blockOf_mem_FP (F.w_unary.comp hZ) (drop_mem_FP hS (rTermOff_unary hZ hG hR)) hJ

/-- A row code times a letter matrix is polynomial-time. -/
theorem vmTrS_FP {A : List Bool → List Bool} (hZ : Z ∈ FP) (hS : S ∈ FP) (hA : A ∈ FP)
    (hR : UnaryFn Rr) (hL : UnaryFn L) :
    (fun q => vmTrS F (Z q) (S q) (A q) (Rr q) (L q)) ∈ FP := by
  have h1 : ∀ {X : List Bool → List Bool}, X ∈ FP → (fun y => X (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hZ1 := h1 hZ
  have hR1 := hR.comp pairFst_mem_FP
  refine flatMap_range_mem_FP' hR (F.sumC_FP hZ1 hR1 ?_)
  exact F.mul_FP (h1 hZ1) (blockOf_mem_FP (F.w_unary.comp (h1 hZ1)) (h1 (h1 hA)) UnaryFn.idx)
    (trE_FP (h1 hZ1) (h1 (h1 hS)) (hR1.comp pairFst_mem_FP)
      ((hL.comp pairFst_mem_FP).comp pairFst_mem_FP) UnaryFn.idx UnaryFn.idxOuter)

/-- The length of a row code. -/
theorem length_rowStep (z s : List Bool) (g R : ℕ) (c : List Bool) (t : ℕ) {a : List Bool}
    (ha : a.length = R * F.w z) : (rowStep F z s g R c t a).length = R * F.w z := by
  unfold rowStep vmTrS
  split_ifs
  · exact ha
  · exact length_flatMap_range_const _ _ _ fun _ => F.length_sumC _ _ _

/-- **The reached row on codes is polynomial-time.** -/
theorem rowS_FP (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G) (hR : UnaryFn Rr)
    (hD : UnaryFn Dd) (hC : C ∈ FP) :
    (fun q => rowS F (Z q) (S q) (G q) (Rr q) (Dd q) (C q)) ∈ FP := by
  have h2 : ∀ {X : List Bool → List Bool}, X ∈ FP → (fun y => X (pairFst (pairFst y))) ∈ FP :=
    fun h => mem_FP_comp ctx₂_mem_FP h
  have hA : (fun y : List Bool => pairSnd (pairFst y)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hG2 := hG.comp ctx₂_mem_FP
  have hslot := slotS_unary hG2 (h2 hC) UnaryFn.idx
  refine loopN_mem_FP (step := fun q t a => rowStep F (Z q) (S q) (G q) (Rr q) (C q) t a)
    ?_ ?_ hD (hR.mul (F.w_unary.comp hZ)) (fun q _ _ ha => length_rowStep _ _ _ _ _ _ ha)
    fun q => length_flatMap_range_const _ _ _ fun _ => length_blockOf _ _ _
  · exact FPPred.ite_mem_FP (FPPred.eq hslot (UnaryFn.const 0)) hA
      (vmTrS_FP (h2 hZ) (h2 hS) hA (hR.comp ctx₂_mem_FP) (hslot.sub (UnaryFn.const 1)))
  · exact flatMap_range_mem_FP' hR (stE_FP (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hS) (hR.comp pairFst_mem_FP) UnaryFn.idx)

end CanonFP

end Counting
