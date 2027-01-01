module

public import SchubertCounting.Paper.CountingFPNormRankCycleCode
public import SchubertCounting.Paper.CountingFPImpScan
public import SchubertCounting.Paper.CountingFPNormRank

/-!
# Choosing the cycle scalar

Scan the same list of trial scalars as the mathematical algorithm. Each trial constructs the
cycle substitution and queries its rank.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- A list of trial scalar codes concatenated in trial order. -/
def trialsCode (F : FieldCode) (z : List Bool) {r : ℕ} (ts : Fin r → F.K z) : List Bool :=
  (List.range r).flatMap fun i => if hi : i < r then F.enc z (ts ⟨i, hi⟩) else F.zero z

/-- Reading one scalar from the trial codes. -/
theorem blockOf_trialsCode (z : List Bool) {r : ℕ} (ts : Fin r → F.K z) {i : ℕ} (hi : i < r) :
    blockOf (F.w z) (trialsCode F z ts) i = F.enc z (ts ⟨i, hi⟩) := by
  unfold trialsCode
  rw [blockOf_flatMap (fun j => by
    split_ifs <;> simp [F.length_enc, F.zero_eq]) r i hi, dite_eq_left hi]

/-- The rank threshold test for one trial scalar. -/
def cycleTrialB (O : CanonOps F G D) (z ss ys path ts : List Bool)
    (e m n h N s i : ℕ) : Bool :=
  let l := wlenS (e * (h * h)) N path
  let a := blockOf (F.w z) ts i
  decide (s ≤ normRankS O z ss e m n (h * l) (cycleSubS F z ys path a e h N))

/-- The index of the first trial scalar reaching the threshold, or the count if there is none. -/
def cycleTrialS (O : CanonOps F G D) (z ss ys path ts : List Bool)
    (e m n h N s r : ℕ) : ℕ :=
  firstIdx (fun i => cycleTrialB O z ss ys path ts e m n h N s i = true) r

/-- The first successful coded trial is the trial used by the mathematical increase. -/
theorem incStep_eq_cycleTrialS (O : CanonOps F G D) (z ss : List Bool)
    {e m n h len N r : ℕ} (B : NormRankOps (F.K z) (Fin e))
    (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) (ds : Fin (len + 1) → Direction e h)
    (ts : Fin r → F.K z) (hts : B.trials = List.ofFn ts) (hl : len + 1 ≤ N) (s : ℕ)
    (hrk : ∀ alpha, normRankS O z ss e m n (h * (len + 1))
        (subCode F z e (h * (len + 1)) (cycSub Y ds alpha)) =
        B.rk (h * (len + 1)) (cycSub Y ds alpha)) :
    let path := wordCode (e * (h * h)) N (cycleWord ds)
    let i := cycleTrialS O z ss (subCode F z e h Y) path (trialsCode F z ts) e m n h N s r
    incStep B Y len ds s = if hi : i < r then some (cycSub Y ds (ts ⟨i, hi⟩)) else none := by
  dsimp only
  let path := wordCode (e * (h * h)) N (cycleWord ds)
  let p := fun alpha => decide (s ≤ B.rk (h * (len + 1)) (cycSub Y ds alpha))
  let t := cycleTrialB O z ss (subCode F z e h Y) path (trialsCode F z ts) e m n h N s
  have hlen : (cycleWord ds).length = len + 1 := by simp [cycleWord]
  have ht (i : ℕ) (hi : i < r) : t i = true ↔ p (ts ⟨i, hi⟩) = true := by
    dsimp only [t, p, path, cycleTrialB]
    rw [wlenS_wordCode _ (hlen.trans_le hl), hlen, blockOf_trialsCode z ts hi,
      cycleSubS_eq F z Y ds hl, hrk]
  change ((B.trials.find? p).map (cycSub Y ds)) = _
  rw [hts, find?_ofFn_firstIdx ts p t ht]
  let i := firstIdx (fun i => t i = true) r
  change Option.map (cycSub Y ds) (if hi : i < r then some (ts ⟨i, hi⟩) else none) =
    if hi : i < r then some (cycSub Y ds (ts ⟨i, hi⟩)) else none
  by_cases hi : i < r <;> simp [hi]

/-- A cycle trial rank test is polynomial-time. -/
theorem cycleTrialB_pred (O : CanonOps F G D) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Ss Ys Path Ts : List Bool → List Bool} {E M N H C S I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSs : Ss ∈ FP) (hYs : Ys ∈ FP) (hPath : Path ∈ FP) (hTs : Ts ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) (hC : UnaryFn C)
    (hS : UnaryFn S) (hI : UnaryFn I) :
    FPPred fun q => cycleTrialB O (Z q) (Ss q) (Ys q) (Path q) (Ts q)
      (E q) (M q) (N q) (H q) (C q) (S q) (I q) = true := by
  have hL := wlenS_unary (hE.mul (hH.mul hH)) hC hPath
  have ha := blockOf_mem_FP (F.w_unary.comp hZ) hTs hI
  have hy := cycleSubS_FP (F := F) hZ hYs hPath ha hE hH hC
  exact (FPPred.le hS (normRankS_unary O hG hD hZ hSs hy hE hM hN (hH.mul hL))).of_iff
    fun q => by simp only [cycleTrialB, decide_eq_true_iff]

/-- Finding the first successful cycle scalar is polynomial-time. -/
theorem cycleTrialS_unary (O : CanonOps F G D) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Ss Ys Path Ts : List Bool → List Bool} {E M N H C S R : List Bool → ℕ}
    (hZ : Z ∈ FP) (hSs : Ss ∈ FP) (hYs : Ys ∈ FP) (hPath : Path ∈ FP) (hTs : Ts ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) (hC : UnaryFn C)
    (hS : UnaryFn S) (hR : UnaryFn R) :
    UnaryFn fun q => cycleTrialS O (Z q) (Ss q) (Ys q) (Path q) (Ts q)
      (E q) (M q) (N q) (H q) (C q) (S q) (R q) := by
  refine UnaryFn.firstIdx_of_iff hR (cycleTrialB_pred O hG hD
    (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hSs)
    (mem_FP_comp pairFst_mem_FP hYs) (mem_FP_comp pairFst_mem_FP hPath)
    (mem_FP_comp pairFst_mem_FP hTs) (hE.comp pairFst_mem_FP) (hM.comp pairFst_mem_FP)
    (hN.comp pairFst_mem_FP) (hH.comp pairFst_mem_FP) (hC.comp pairFst_mem_FP)
    (hS.comp pairFst_mem_FP) UnaryFn.idx) fun q i _ => ?_
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

end FPNormRank

end Counting

