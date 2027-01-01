module

public import SchubertCounting.Paper.CountingFPCanonKrylov
public import SchubertCounting.Paper.CountingFPCanonSpan
public import SchubertCounting.Paper.CountingFPCanonSolve

/-!
# The selection test of a round on codes

In a round of the full canonical form the candidates after the words `T` of the
previous round are numbered `t < 1 + 2gD`: `t = 0` is the empty word and `t = 1 + 2g i + l` is word
`i` followed by the letter of index `l` (`Counting.CanonFP.candW`, on codes
`Counting.CanonFP.candS`). Candidate `t` is kept when its vector is not in the span of the
vectors of the candidates before it in the order (`Counting.CanonFP.keptB`); the span test is
`Counting.CanonFP.solvB` on the matrix of those vectors (`Counting.CanonFP.keptB_iff`). The
order is a comparison `cmp` of word codes, which is polynomial-time and decides the order on
words of length at most `D`.
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP Matrix Submodule

/-- A comparison of word codes: number of letter pairs `g`, number of slots `D`, two codes. -/
abbrev WordCmp := ℕ → ℕ → List Bool → List Bool → Bool

/-- The number of candidates of a round after at most `D` words. -/
def nCand (g D : ℕ) : ℕ := 1 + 2 * g * D

/-- Candidate `t` after the words of a list code `c`: the empty word for `t = 0`, otherwise
word `(t - 1) / 2g` followed by the letter of index `(t - 1) % 2g`. -/
def candS (g D : ℕ) (c : List Bool) (t : ℕ) : List Bool :=
  if t = 0 then emptyW g D else appS g D (wordAt g D c ((t - 1) / (2 * g))) ((t - 1) % (2 * g))

/-- Candidate `t` is a valid candidate: `t = 0` or its word index is a word of `c`. -/
def validB (g : ℕ) (c : List Bool) (t : ℕ) : Bool := decide (t = 0 ∨ (t - 1) / (2 * g) < uval c)

/-- Candidate `t'` is a valid candidate before candidate `t`. -/
def predB (cmp : WordCmp) (g D : ℕ) (c : List Bool) (t' t : ℕ) : Bool :=
  validB g c t' && cmp g D (candS g D c t') (candS g D c t)

variable (F : FieldCode)

/-- The code of the matrix whose column `t'` is the vector of candidate `t'` if it is before
candidate `t`, and zero otherwise. -/
def predMat (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) (t : ℕ) :
    List Bool :=
  (List.range (R * nCand g D)).flatMap fun u =>
    if predB cmp g D c (u % nCand g D) t = true then
      blockOf (F.w z) (vecS F z s g R D (candS g D c (u % nCand g D))) (u / nCand g D)
    else F.zero z

/-- **Candidate `t` is kept**: it is a candidate and its vector is not in the span of the
vectors of the candidates before it. -/
def keptB (z s : List Bool) (cmp : WordCmp) (g R D : ℕ) (c : List Bool) (t : ℕ) : Bool :=
  validB g c t && !solvB F z R (nCand g D) (predMat F z s cmp g R D c t)
    (vecS F z s g R D (candS g D c t))

/-! ### Candidates as words -/

section Words

variable {g D : ℕ}

/-- Candidate `t` after the words `T`. -/
def candW (T : List (List (Fin g × Bool))) (t : ℕ) : List (Fin g × Bool) :=
  if h : t = 0 ∨ g = 0 then [] else
    T.getD ((t - 1) / (2 * g)) [] ++ [letOf ((t - 1) % (2 * g)) (Nat.mod_lt _ (by omega))]

/-- Candidate `t` is a valid candidate after the words `T`. -/
def ValidW (T : List (List (Fin g × Bool))) (t : ℕ) : Prop :=
  t = 0 ∨ (t - 1) / (2 * g) < T.length

/-- Candidates on codes. -/
theorem candS_listCode {T : List (List (Fin g × Bool))} (hT : T.length ≤ D)
    (hTl : ∀ q ∈ T, q.length < D) {t : ℕ} (ht : t < nCand g D) :
    candS g D (listCode g D T) t = wordCode g D (candW T t) := by
  unfold candS candW
  by_cases h0 : t = 0
  · simp [h0, emptyW_eq]
  have hg : 0 < g ∧ 0 < D := by
    unfold nCand at ht
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h; omega
    rcases Nat.eq_zero_or_pos D with h' | h'
    · subst h'; omega
    exact ⟨h, h'⟩
  have hi : (t - 1) / (2 * g) < D := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    unfold nCand at ht
    have : 2 * g * D = D * (2 * g) := by ring
    omega
  rw [ite_eq_right h0, dite_eq_right (by omega), wordAt_listCode T hT hi]
  refine appS_wordCode _ ?_ _
  rcases Nat.lt_or_ge ((t - 1) / (2 * g)) T.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact hTl _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    exact hg.2

/-- Validity on codes. -/
theorem validB_listCode {T : List (List (Fin g × Bool))} (hT : T.length ≤ D) (t : ℕ) :
    validB g (listCode g D T) t = true ↔ ValidW T t := by
  rw [validB, uval_listCode T hT, decide_eq_true_eq]
  rfl

/-- **The candidates** after `T` are the empty word and the one-letter extensions of members
of `T`. -/
theorem isCand_iff {T : List (List (Fin g × Bool))} (hT : T.length ≤ D) (x : List (Fin g × Bool)) :
    IsCand T x ↔ ∃ t < nCand g D, ValidW T t ∧ candW T t = x := by
  constructor
  · rintro (rfl | ⟨q, hq, ℓ, rfl⟩)
    · exact ⟨0, by unfold nCand; omega, Or.inl rfl, by simp [candW]⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have hl := letIdx_lt ℓ
    have hg : 0 < g := by omega
    have e1 : (2 * g * i + letIdx ℓ) / (2 * g) = i := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, add_zero]
    have e2 : (2 * g * i + letIdx ℓ) % (2 * g) = letIdx ℓ := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    refine ⟨1 + (2 * g * i + letIdx ℓ), ?_, Or.inr ?_, ?_⟩
    · unfold nCand
      have : 2 * g * i + 2 * g ≤ 2 * g * D := by nlinarith
      omega
    · rw [Nat.add_sub_cancel_left, e1]; exact hi
    · unfold candW
      rw [dite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel_left, e1, e2, List.getD_eq_getElem _ _ hi, letOf_letIdx]
  · rintro ⟨t, -, hv, rfl⟩
    unfold candW
    split_ifs with h
    · exact Or.inl rfl
    · rcases hv with h0 | hv
      · exact absurd (Or.inl h0) h
      · refine Or.inr ⟨_, ?_, _, rfl⟩
        rw [List.getD_eq_getElem _ _ hv]
        exact List.getElem_mem hv

/-- The length of a candidate. -/
theorem length_candW {T : List (List (Fin g × Bool))} {j : ℕ} (hTl : ∀ q ∈ T, q.length ≤ j)
    (t : ℕ) : (candW T t).length ≤ j + 1 := by
  unfold candW
  split_ifs
  · simp
  · rw [List.length_append, List.length_singleton]
    rcases Nat.lt_or_ge ((t - 1) / (2 * g)) T.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact Nat.add_le_add_right (hTl _ (List.getElem_mem h)) 1
    · rw [List.getD_eq_default _ _ h]
      simp

/-- Candidates have length at most `D`. -/
theorem length_candW_le {T : List (List (Fin g × Bool))} (hTl : ∀ q ∈ T, q.length < D) {t : ℕ}
    (ht : t < nCand g D) : (candW T t).length ≤ D := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simp [candW]
  have hD : 0 < D := by
    unfold nCand at ht
    rcases Nat.eq_zero_or_pos D with h' | h'
    · subst h'; omega
    · exact h'
  have := length_candW (j := D - 1) (fun q hq => by have := hTl q hq; omega) t
  omega

end Words

/-! ### The selection test -/

section Test

variable {F} {z : List Bool} {g R d D : ℕ} (Rp : LinRep (F.K z) (Fin g × Bool) (Fin d))
  {cmp : WordCmp} {r : List (Fin g × Bool) → List (Fin g × Bool) → Prop}

open Classical in
/-- **The selection test on codes**: candidate `t` is kept exactly when it is a candidate and
its vector is not in the span of the vectors of the candidates before it. -/
theorem keptB_iff (hd : d ≤ R) {T : List (List (Fin g × Bool))} (hT : T.length ≤ D)
    (hTl : ∀ q ∈ T, q.length < D)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ r u v))
    {t : ℕ} (ht : t < nCand g D) :
    keptB F z (repCode F z g R Rp) cmp g R D (listCode g D T) t = true ↔
      ValidW T t ∧ vecW (padRep R Rp) (candW T t) ∉ span (F.K z)
        ((fun t' => vecW (padRep R Rp) (candW T t')) ''
          {t' | t' < nCand g D ∧ (ValidW T t' ∧ r (candW T t') (candW T t))}) := by
  set P := padRep R Rp
  have hcand : ∀ t' < nCand g D, candS g D (listCode g D T) t' = wordCode g D (candW T t') :=
    fun t' h => candS_listCode hT hTl h
  have hvec : ∀ t' < nCand g D, vecS F z (repCode F z g R Rp) g R D
      (candS g D (listCode g D T) t') = F.vecEnc z (padVec (vecW P (candW T t'))) R :=
    fun t' h => by rw [hcand t' h, vecS_wordCode Rp hd _ (length_candW_le hTl h)]; rfl
  have hpred : ∀ t' < nCand g D, predB cmp g D (listCode g D T) t' t = true ↔
      (ValidW T t' ∧ r (candW T t') (candW T t)) := fun t' h => by
    rw [predB, Bool.and_eq_true, validB_listCode hT, hcand t' h, hcand t ht,
      hcmp _ _ (length_candW_le hTl h) (length_candW_le hTl ht)]
  have hn : 0 < nCand g D := by unfold nCand; omega
  have hmat : predMat F z (repCode F z g R Rp) cmp g R D (listCode g D T) t = F.matEnc z
      (fun a t' => if ValidW T t' ∧ r (candW T t') (candW T t) then
        padVec (vecW P (candW T t')) a else 0) R (nCand g D) := by
    unfold predMat
    conv_rhs => unfold FieldCode.matEnc
    refine List.flatMap_congr fun u hu => ?_
    beta_reduce
    have hu' := List.mem_range.1 hu
    have ht' := Nat.mod_lt u hn
    have ha : u / nCand g D < R := (Nat.div_lt_iff_lt_mul hn).2 hu'
    by_cases hp : ValidW T (u % nCand g D) ∧ r (candW T (u % nCand g D)) (candW T t)
    · rw [ite_eq_left ((hpred _ ht').2 hp), ite_eq_left hp, hvec _ ht', F.blockOf_vecEnc z _ ha]
    · rw [ite_eq_right (mt (hpred _ ht').1 hp), ite_eq_right hp, F.zero_eq]
  rw [keptB, Bool.and_eq_true, validB_listCode hT, Bool.not_eq_true', hmat, hvec t ht,
    Bool.eq_false_iff, ne_eq, solvB_enc, exists_solves_iff_mem_span]

end Test

/-! ### Polynomial time -/

variable {F} {Z S C : List Bool → List Bool} {G Rr Dd T T' : List Bool → ℕ}
  {cmp : List Bool → WordCmp}

/-- A comparison of word codes with a polynomial-time context. -/
def CmpFP (cmp : List Bool → WordCmp) : Prop :=
  ∀ {Gg Dd : List Bool → ℕ} {Z X Y : List Bool → List Bool}, Z ∈ FP → UnaryFn Gg → UnaryFn Dd →
    X ∈ FP → Y ∈ FP → FPPred fun q => cmp (Z q) (Gg q) (Dd q) (X q) (Y q) = true

/-- The number of candidates is a polynomial-time number. -/
theorem nCand_unary (hG : UnaryFn G) (hD : UnaryFn Dd) : UnaryFn fun q => nCand (G q) (Dd q) :=
  ((UnaryFn.const 1).add (((UnaryFn.const 2).mul hG).mul hD)).of_eq fun _ => rfl

/-- Candidates on codes are polynomial-time. -/
theorem candS_FP (hG : UnaryFn G) (hD : UnaryFn Dd) (hC : C ∈ FP) (hT : UnaryFn T) :
    (fun q => candS (G q) (Dd q) (C q) (T q)) ∈ FP := by
  have h2g := (UnaryFn.const 2).mul hG
  have ht1 := hT.sub (UnaryFn.const 1)
  exact FPPred.ite_mem_FP (FPPred.eq hT (UnaryFn.const 0)) (emptyW_FP hG hD)
    (appS_FP hG hD (wordAt_FP hG hD hC (ht1.div h2g)) (ht1.mod h2g))

/-- Validity is a polynomial-time test. -/
theorem validB_FP (hG : UnaryFn G) (hC : C ∈ FP) (hT : UnaryFn T) :
    FPPred fun q => validB (G q) (C q) (T q) = true :=
  (FPPred.or (FPPred.eq hT (UnaryFn.const 0)) (FPPred.lt ((hT.sub (UnaryFn.const 1)).div
    ((UnaryFn.const 2).mul hG)) (uval_unary hC))).of_iff fun q => by simp [validB]

/-- Precedence is a polynomial-time test. -/
theorem predB_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hG : UnaryFn G) (hD : UnaryFn Dd)
    (hC : C ∈ FP) (hT : UnaryFn T) (hT' : UnaryFn T') :
    FPPred fun q => predB (cmp (Z q)) (G q) (Dd q) (C q) (T' q) (T q) = true :=
  (FPPred.and (validB_FP hG hC hT') (hcmp hZ hG hD (candS_FP hG hD hC hT')
    (candS_FP hG hD hC hT))).of_iff fun q => by simp [predB]

/-- **The selection test is polynomial-time.** -/
theorem keptB_FP (hcmp : CmpFP cmp) (hZ : Z ∈ FP) (hS : S ∈ FP) (hG : UnaryFn G)
    (hR : UnaryFn Rr) (hD : UnaryFn Dd) (hC : C ∈ FP) (hT : UnaryFn T) :
    FPPred fun q => keptB F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q) (T q) = true := by
  have h1 : ∀ {Y : List Bool → List Bool}, Y ∈ FP → (fun y => Y (pairFst y)) ∈ FP :=
    fun h => mem_FP_comp pairFst_mem_FP h
  have hG1 := hG.comp pairFst_mem_FP
  have hD1 := hD.comp pairFst_mem_FP
  have hn1 := nCand_unary hG1 hD1
  have ht' := UnaryFn.idx.mod hn1
  have hmat : (fun q => predMat F (Z q) (S q) (cmp (Z q)) (G q) (Rr q) (Dd q) (C q) (T q)) ∈ FP :=
    flatMap_range_mem_FP' (hR.mul (nCand_unary hG hD)) (FPPred.ite_mem_FP
      (predB_FP hcmp (h1 hZ) hG1 hD1 (h1 hC) (hT.comp pairFst_mem_FP) ht')
      (blockOf_mem_FP (F.w_unary.comp (h1 hZ)) (vecS_FP (h1 hZ) (h1 hS) hG1
        (hR.comp pairFst_mem_FP) hD1 (candS_FP hG1 hD1 (h1 hC) ht')) (UnaryFn.idx.div hn1))
      (F.zero_FP' (h1 hZ)))
  exact (FPPred.and (validB_FP hG hC hT) (solvB_FP (F := F) hZ hmat (vecS_FP (F := F) hZ hS hG hR hD
    (candS_FP hG hD hC hT)) hR (nCand_unary hG hD)).not).of_iff fun q => by simp [keptB]

end CanonFP

end Counting
