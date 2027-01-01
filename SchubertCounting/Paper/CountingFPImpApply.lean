module

public import SchubertCounting.Paper.CountingFPImpTens

/-!
# The improving-product subroutine from tensor ranks

Each test compares rank increments from chain matrices. The retaining test is evaluated
only when no retained chain yields an improving product.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix

variable {K E F : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype F] [DecidableEq F] {n h : ℕ}

/-- The test for improvement by one direction, decided by tensor ranks. -/
def testImproving (B : NormRankOps K F) (Y : F → Matrix (Fin h) (Fin h) K)
    (N : ℕ) (js : List (F × Fin h × Fin h)) (j : F × Fin h × Fin h) : Bool :=
  decide (chainRk B Y N [(j :: js, none)] true + chainRk B Y N [(js, some j)] false <
    chainRk B Y N [(js, some j)] true + chainRk B Y N [(j :: js, none)] false)

/-- The test for retaining an extension of a chain, decided by tensor ranks. -/
def testRetain (B : NormRankOps K F) (Y : F → Matrix (Fin h) (Fin h) K) (N : ℕ)
    (Rs : List (List (F × Fin h × Fin h))) (js : List (F × Fin h × Fin h))
    (j : F × Fin h × Fin h) : Bool :=
  let A := retainedReads Rs
  let B' := A ++ [(js, some j)]
  decide (chainRk B Y N A true + chainRk B Y N B' false <
    chainRk B Y N B' true + chainRk B Y N A false)

/-- One more than the length of the longest list. -/
def chainSlotCount {J : Type*} (Rs : List (List J)) : ℕ :=
  (Rs.map List.length).foldr max 0 + 1

/-- Every list fits in the slot count, including its initial slot. -/
theorem length_lt_chainSlotCount {J : Type*} {Rs : List (List J)} {js : List J}
    (hjs : js ∈ Rs) : js.length < chainSlotCount Rs := by
  rw [chainSlotCount, Nat.lt_succ_iff]
  induction Rs with
  | nil => simp at hjs
  | cons p Rs ih =>
    change js.length ≤ max p.length ((Rs.map List.length).foldr max 0)
    rcases List.mem_cons.1 hjs with rfl | hjs
    · exact le_max_left _ _
    · exact (ih hjs).trans (le_max_right _ _)

/-- The improving test detects when the direction leaves the range of the current matrix. -/
theorem testImproving_iff {C : F → Matrix (Fin n) (Fin n) E} {B : NormRankOps K F} (hB : B.Spec C)
    (Y : F → Matrix (Fin h) (Fin h) K) {N : ℕ} {js : List (F × Fin h × Fin h)}
    (hN : js.length + 1 < N) (j : F × Fin h × Fin h) :
    testImproving B Y N js j = true ↔
      ¬ (chainSub (tensMat C Y) (dirMat C) js).map (mulVecRight (dirMat C j)) ≤
        LinearMap.range (mulVecRight (tensMat C Y)) := by
  simp only [testImproving, decide_eq_true_iff, chainRk_eq hB]
  exact improveRanks_lt_iff (tensMat C Y) (dirMat C) hN j

/-- When the improving test fails, the retaining test detects a new chain outside the span. -/
theorem testRetain_iff {C : F → Matrix (Fin n) (Fin n) E} {B : NormRankOps K F} (hB : B.Spec C)
    (Y : F → Matrix (Fin h) (Fin h) K) {N : ℕ} {Rs : List (List (F × Fin h × Fin h))}
    (hnil : [] ∈ Rs) (hRs : ∀ p ∈ Rs, p.length < N) {js : List (F × Fin h × Fin h)}
    (hjs : js.length < N) (j : F × Fin h × Fin h)
    (hi : testImproving B Y (js.length + 2) js j = false) :
    testRetain B Y N Rs js j = true ↔
      ¬ chainSub (tensMat C Y) (dirMat C) (j :: js) ≤ retSpan (tensMat C Y) (dirMat C) Rs := by
  have hr : (chainSub (tensMat C Y) (dirMat C) js).map (mulVecRight (dirMat C j)) ≤
      LinearMap.range (mulVecRight (tensMat C Y)) := by
    by_contra hne
    have ht := (testImproving_iff hB Y (N := js.length + 2) (by omega) j).2 hne
    exact Bool.false_ne_true (hi.symm.trans ht)
  simp only [testRetain, decide_eq_true_iff, chainRk_eq hB]
  exact extendRanks_lt_iff (tensMat C Y) (dirMat C) hnil hRs hjs j hr

/-- The improving-product search with both of its tests computed from tensor ranks. -/
def withImpNormRank (n : ℕ) (B : NormRankOps K F) (dirs : (b : ℕ) → List
    (F × Fin b × Fin b)) : NormRankOps K F :=
  withNormImp n B dirs
    (fun _ Y js j => testImproving B Y (js.length + 2) js j)
    (fun _ Y Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j)

/-- The search with rank tests meets the specification of the improving-product subroutine. -/
theorem withImpNormRank_spec {C : F → Matrix (Fin n) (Fin n) E} {B : NormRankOps K F}
    (hB : B.Spec C)
    {dirs : (b : ℕ) → List (F × Fin b × Fin b)} (hdirs : ∀ h d, d ∈ dirs h) :
    (withImpNormRank n B dirs).Spec C := by
  apply withNormImp_spec hB hdirs
  · intro h Y js j
    exact testImproving_iff hB Y (by omega) j
  · intro h Y Rs hn js _ j hi
    exact testRetain_iff hB Y hn
      (fun p hp => length_lt_chainSlotCount (List.mem_cons_of_mem _ hp))
      (length_lt_chainSlotCount List.mem_cons_self) j hi

end FPNormRank

end Counting
