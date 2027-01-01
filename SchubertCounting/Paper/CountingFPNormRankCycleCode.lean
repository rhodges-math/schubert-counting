module

public import SchubertCounting.Paper.CountingFPNormRankSubst
public import SchubertCounting.Paper.CountingRankNormAlgoStep
public import SchubertCounting.Paper.CountingFPImpCode

/-!
# Coding the improving cycle

Each entry is the original tensor entry on the diagonal of the cycle, plus the trial scalar
when the transition follows a recorded direction.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable (F : FieldCode) (z : List Bool)

/-- The word of directions in chronological order around the cycle. -/
def cycleWord {e h l : ℕ} (ds : Fin l → Direction e h) : List (Fin (e * (h * h)) × Bool) :=
  List.ofFn fun p => dirLetter (ds p)

/-- One entry of the cycle substitution. -/
def cycleEntryS (ys path alpha : List Bool) (e h l f p q : ℕ) : List Bool :=
  F.addC z
    (if p % l = q % l then ryS F z ys h f (p / l) (q / l) else F.zero z)
    (if p % l = (q % l + 1) % l ∧ slotS (e * (h * h)) path (q % l) =
        dirDigit h f (p / l) (q / l) then alpha else F.zero z)

/-- The entire cycle substitution at one trial scalar. -/
def cycleSubS (ys path alpha : List Bool) (e h N : ℕ) : List Bool :=
  let l := wlenS (e * (h * h)) N path
  let k := h * l
  (List.range (e * (k * k))).flatMap fun v =>
    cycleEntryS F z ys path alpha e h l (v / (k * k)) (v % (k * k) / k) (v % (k * k) % k)

private theorem cycleEntryS_eq {e h len N : ℕ} (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
    (ds : Fin (len + 1) → Direction e h) (hN : len + 1 ≤ N) (alpha : F.K z)
    (f : Fin e) (p q : Fin (h * (len + 1))) :
    cycleEntryS F z (subCode F z e h Y) (wordCode _ N (cycleWord ds)) (F.enc z alpha)
      e h (len + 1) f p q = F.enc z (cycSub Y ds alpha f p q) := by
  let r : Fin h × Fin (len + 1) := finProdFinEquiv.symm p
  let s : Fin h × Fin (len + 1) := finProdFinEquiv.symm q
  have hf := f.isLt
  have hr := r.1.isLt
  have hs := s.1.isLt
  have hpos : (q : ℕ) % (len + 1) < len + 1 := s.2.isLt
  have hslot : slotS (e * (h * h)) (wordCode _ N (cycleWord ds)) (q % (len + 1)) =
      dirDigit h (ds s.2).1 (ds s.2).2.1 (ds s.2).2.2 := by
    rw [slotS_wordCode _ (hpos.trans_le hN), slotVal,
      List.getElem?_eq_getElem (by simpa [cycleWord] using hpos)]
    simp only [cycleWord, List.getElem_ofFn, Option.elim_some, letIdx_dirLetter]
    rfl
  have hdiag : (p : ℕ) % (len + 1) = q % (len + 1) ↔ r.2 = s.2 := by
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hnext : (p : ℕ) % (len + 1) = (q % (len + 1) + 1) % (len + 1) ↔ r.2 = s.2 + 1 := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rfl
  have hdir : dirDigit h (ds s.2).1 (ds s.2).2.1 (ds s.2).2.2 =
      dirDigit h f (p / (len + 1)) (q / (len + 1)) ↔ ds s.2 = (f, r.1, s.1) :=
    dirDigit_eq_iff (ds s.2) (f, r.1, s.1)
  have hbase : (if r.2 = s.2 then ryS F z (subCode F z e h Y) h f r.1 s.1 else F.zero z) =
      F.enc z (if r.2 = s.2 then Y f r.1 s.1 else 0) := by
    rw [ryS_subCode Y hf hr hs]
    split_ifs <;> simp [yAt, hf, hr, hs, F.zero_eq]
  have hedge : (if r.2 = s.2 + 1 ∧ ds s.2 = (f, r.1, s.1) then F.enc z alpha else F.zero z) =
      F.enc z (alpha * (if r.2 = s.2 + 1 ∧ ds s.2 = (f, r.1, s.1) then 1 else 0)) := by
    split_ifs <;> simp [F.zero_eq]
  unfold cycleEntryS
  simp only [hslot, hdiag, hnext, hdir]
  change F.addC z (if r.2 = s.2 then ryS F z (subCode F z e h Y) h f r.1 s.1 else F.zero z) _ = _
  rw [hbase, hedge, F.addC_enc]
  rfl

/-- The cycle routine returns exactly the code of the mathematical cycle substitution. -/
theorem cycleSubS_eq {e h len N : ℕ} (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
    (ds : Fin (len + 1) → Direction e h) (hN : len + 1 ≤ N) (alpha : F.K z) :
    cycleSubS F z (subCode F z e h Y) (wordCode _ N (cycleWord ds)) (F.enc z alpha) e h N =
      subCode F z e (h * (len + 1)) (cycSub Y ds alpha) := by
  rw [cycleSubS]
  dsimp only
  rw [wlenS_wordCode _ (by simpa [cycleWord] using hN)]
  simp only [cycleWord, List.length_ofFn]
  unfold subCode
  refine flatMap_range_congr fun v hv => ?_
  have hf := div_lt_of_lt_mul' hv
  have hp := div_lt_of_lt_mul' (mod_lt_of_lt_mul' hv)
  have hq := mod_lt_of_lt_mul' (mod_lt_of_lt_mul' hv)
  have hfit : v / ((h * (len + 1)) * (h * (len + 1))) < e ∧
      v % ((h * (len + 1)) * (h * (len + 1))) / (h * (len + 1)) < h * (len + 1) ∧
      v % ((h * (len + 1)) * (h * (len + 1))) % (h * (len + 1)) < h * (len + 1) := ⟨hf, hp, hq⟩
  rw [yAt, dite_eq_left hfit]
  exact cycleEntryS_eq F z Y ds hN alpha ⟨_, hf⟩ ⟨_, hp⟩ ⟨_, hq⟩

variable {F z}

private theorem cycleEntryS_FP {Z Ys Path Alpha : List Bool → List Bool}
    {E H L Fi P Q : List Bool → ℕ} (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hPath : Path ∈ FP)
    (hAlpha : Alpha ∈ FP) (hE : UnaryFn E) (hH : UnaryFn H) (hL : UnaryFn L)
    (hF : UnaryFn Fi) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun x => cycleEntryS F (Z x) (Ys x) (Path x) (Alpha x) (E x) (H x) (L x)
      (Fi x) (P x) (Q x)) ∈ FP := by
  have hzero := F.zero_FP' hZ
  have hA := hP.div hL
  have hB := hQ.div hL
  have hp := hP.mod hL
  have hq := hQ.mod hL
  have hg := hE.mul (hH.mul hH)
  have hslot := slotS_unary hg hPath hq
  have hdigit : UnaryFn fun x => dirDigit (H x) (Fi x) (P x / L x) (Q x / L x) :=
    ((UnaryFn.const 2).mul ((hF.mul (hH.mul hH)).add ((hA.mul hH).add hB))).add (UnaryFn.const 1)
  unfold cycleEntryS
  exact F.addC_FP hZ (FPPred.ite_mem_FP (FPPred.eq hp hq)
    (ryS_FP (F := F) hZ hYs hH hF hA hB) hzero)
    (FPPred.ite_mem_FP ((FPPred.eq hp ((hq.add (UnaryFn.const 1)).mod hL)).and
      (FPPred.eq hslot hdigit)) hAlpha hzero)

/-- Forming the cycle substitution for a trial scalar is polynomial-time. -/
theorem cycleSubS_FP {Z Ys Path Alpha : List Bool → List Bool} {E H N : List Bool → ℕ}
    (hZ : Z ∈ FP) (hYs : Ys ∈ FP) (hPath : Path ∈ FP) (hAlpha : Alpha ∈ FP)
    (hE : UnaryFn E) (hH : UnaryFn H) (hN : UnaryFn N) :
    (fun x => cycleSubS F (Z x) (Ys x) (Path x) (Alpha x) (E x) (H x) (N x)) ∈ FP := by
  have hl := wlenS_unary (hE.mul (hH.mul hH)) hN hPath
  have hk := hH.mul hl
  have hk' := hk.comp pairFst_mem_FP
  have hk2 := hk'.mul hk'
  have hi := UnaryFn.idx
  exact flatMap_range_mem_FP' (hE.mul (hk.mul hk)) (cycleEntryS_FP
    (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hYs)
    (mem_FP_comp pairFst_mem_FP hPath) (mem_FP_comp pairFst_mem_FP hAlpha)
    (hE.comp pairFst_mem_FP) (hH.comp pairFst_mem_FP) (hl.comp pairFst_mem_FP)
    (hi.div hk2) ((hi.mod hk2).div hk') ((hi.mod hk2).mod hk'))

end FPNormRank

end Counting

