module

public import SchubertCounting.Paper.CountingFPNormRankDown
public import SchubertCounting.Paper.CountingFPNormRankTrial
public import SchubertCounting.Paper.CountingFPImpStateFP

/-!
# A rank-increasing step on codes

At an exact whole-block rank, search for an improving product and test its cycle
substitution at the trial scalars. A fractional block rank or a successful increase
calls the size reduction routine. A terminated state is a fixed point.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- Upper bound on the tensor size in the cycle and rounding steps. -/
def algoCapacity (n : ℕ) : ℕ := (n + 1) * (n * (n + 1) + 1)

/-- Upper bound on the largest substitution passed to an ordinary or chain rank query. -/
def algoQueryCap (n : ℕ) : ℕ :=
  let N := n * (n + 1) + 2
  max (algoCapacity n) ((N * N + 1) * (n + 1))

/-- The tensor capacity covers every size up to the rank algorithm's `n + 1` bound. -/
theorem le_algoCapacity (n : ℕ) : n + 1 ≤ algoCapacity n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- A substitution whose chain count is bounded by its dimension fits the query cap. -/
theorem le_algoQueryCap {n h : ℕ} (hh : h ≤ n + 1) {r : ℕ} (hr : r ≤ n * h + 2) :
    (r * (n * h + 2) + 1) * h ≤ algoQueryCap n := by
  have hN := (Nat.mul_le_mul_left n hh)
  exact le_trans (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul (hr.trans (Nat.add_le_add_right hN 2))
      (Nat.add_le_add_right hN 2)) 1) hh) (le_max_right _ _)

/-- The tensor size bound has a polynomial-time unary code. -/
theorem algoCapacity_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun q => algoCapacity (N q) :=
  let hn := hN.add (UnaryFn.const 1)
  hn.mul ((hN.mul hn).add (UnaryFn.const 1))

/-- One step of the rank algorithm on substitution states. -/
def normRankStepS (O : CanonOps F G D) (z ss ts : List Bool) (R : ℕ → List Bool → ℕ → List Bool)
    (e m n U r : ℕ) (state : List Bool) : List Bool :=
  let h := subSizeS state
  let ys := subDataS F z e U h state
  let rho := normRankS O z ss e m n h ys
  let t := rho / h
  if rho = t * h then
    let path := impRunS O z ss ys e m n h
    if path = [] then state else
      let N := n * h + 2
      let l := wlenS (e * (h * h)) N path
      let i := cycleTrialS O z ss ys path ts e m n h N (rho * l + 1) r
      if i < r then
        let ys' := cycleSubS F z ys path (blockOf (F.w z) ts i) e h N
        roundDownS F z R e U (t + 1) (h * l) ys'
      else state
  else roundDownS F z R e U (t + 1) h ys

/-- A rank step keeps the state's width fixed. -/
theorem length_normRankStepS (O : CanonOps F G D) (z ss ts : List Bool)
    (R : ℕ → List Bool → ℕ → List Bool) (e m n U r : ℕ) (state : List Bool)
    (hs : state.length = stateLen F z e U) :
    (normRankStepS O z ss ts R e m n U r state).length = stateLen F z e U := by
  dsimp only [normRankStepS]
  split_ifs <;> first | exact hs | apply length_roundDownS

/-- A coded rank-increasing step is polynomial-time. -/
theorem normRankStepS_FP (O : CanonOps F G D) (hG : UnaryFn G) (hD : UnaryFn D)
    {R : List Bool → ℕ → List Bool → ℕ → List Bool} (hR : NormRoundFP R)
    {X Z Ss Ts S : List Bool → List Bool} {E M N U T : List Bool → ℕ}
    (hX : X ∈ FP) (hZ : Z ∈ FP) (hSs : Ss ∈ FP) (hTs : Ts ∈ FP) (hS : S ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hU : UnaryFn U) (hT : UnaryFn T) :
    (fun q => normRankStepS O (Z q) (Ss q) (Ts q) (R (X q)) (E q) (M q) (N q) (U q) (T q) (S q))
      ∈ FP := by
  have hh := subSizeS_unary hS
  have hys := subDataS_FP (F := F) hZ hS hE hU hh
  have hr := normRankS_unary O hG hD hZ hSs hys hE hM hN hh
  have ht := hr.div hh
  have hpath := impRunS_FP O hG hD hZ hSs hys hE hM hN hh
  have hC := (hN.mul hh).add (UnaryFn.const 2)
  have hL := wlenS_unary (hE.mul (hh.mul hh)) hC hpath
  have hi := cycleTrialS_unary O hG hD hZ hSs hys hpath hTs hE hM hN hh hC
    ((hr.mul hL).add (UnaryFn.const 1)) hT
  have hys' := cycleSubS_FP (F := F) hZ hys hpath
    (blockOf_mem_FP (F.w_unary.comp hZ) hTs hi) hE hh hC
  have hnext := ht.add (UnaryFn.const 1)
  exact FPPred.ite_mem_FP (FPPred.eq hr (ht.mul hh))
    (FPPred.ite_mem_FP (FPPred.eqString hpath (constFn_mem_FP [])) hS
      (FPPred.ite_mem_FP (FPPred.lt hi hT)
        (roundDownS_FP hR hX hZ hys' hE hU hnext (hh.mul hL)) hS))
    (roundDownS_FP hR hX hZ hys hE hU hnext hh)

end FPNormRank

end Counting

