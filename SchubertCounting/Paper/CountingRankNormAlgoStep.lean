module

public import SchubertCounting.Paper.CountingRankNormAlgoChain
public import SchubertCounting.Paper.CountingRankNormAlgoCycle
public import SchubertCounting.Paper.CountingRankSecondReduce

/-!
# One step of the algorithm for the maximum normalized rank

The algorithm for the maximum normalized rank keeps a substitution `Y` of size `h` over a fixed
field `K` and the matrix `M(Y) = ∑_i C_i ⊗ Y_i` over a division ring `E ⊇ K`. It uses four
subroutines, collected in `NormRankOps`: a list of trial scalars in `K`, the rank of `M(Y)`, an
improving product of length at most `rank M(Y)` as its list of directions (by linear algebra),
and the rounding of the rank to whole blocks. `NormRankOps.Spec` states what they return.

The step (`normRankStep`): with `ρ = rank M(Y)` and `t = ⌊ρ/h⌋`,
* if `ρ > th`, round to `t + 1` whole blocks and reduce the size (`roundDown`);
* if `ρ = th` and an improving product `ds` of length `l` exists, place the directions on an
  `l`-cycle (`cycSub`), choose the scalar among the trials by rank tests (`findScalar`), round to
  `t + 1` whole blocks at size `hl` and reduce the size;
* otherwise stop.

* `roundDown_spec`: **rounding and size reduction** give size `h' ≤ t + 1` and rank `≥ th'`;
* `incStep_spec`: **the increase** returns a substitution of size `hl` and rank `> thl`;
* `normRankStep_some`, `normRankStep_none`: each step raises `⌊ρ/h⌋`; a stop has `ρ = th` and no
  improving product.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

/-- A substitution `Y_i ∈ Mat_h(K)` of some size `h`. -/
abbrev SizedSubst (K F : Type*) := Σ h : ℕ, F → Matrix (Fin h) (Fin h) K

/-- The subroutines of the algorithm for the maximum normalized rank. -/
structure NormRankOps (K F : Type*) where
  /-- The trial scalars. -/
  trials : List K
  /-- The rank of `M(Y)`. -/
  rk : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → ℕ
  /-- An improving product, given by its length `l` and its `l + 1` directions. -/
  imp : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) →
    Option (Σ len : ℕ, Fin (len + 1) → F × Fin h × Fin h)
  /-- The rounding to `t` whole blocks. -/
  round : (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → ℕ → F → Matrix (Fin h) (Fin h) K

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}

/-- What the subroutines return, for the matrices `C_i`. -/
structure NormRankOps.Spec (O : NormRankOps K F) (C : F → Matrix (Fin n) (Fin n) E) : Prop where
  nodup : O.trials.Nodup
  rk_eq : ∀ h Y, O.rk h Y = rightRank (tensMat C Y)
  imp_some : ∀ h Y len ds, O.imp h Y = some ⟨len, ds⟩ →
    (∃ xs, IsImpSeq (tensMat C Y) (dirMat C) xs ds) ∧ len ≤ rightRank (tensMat C Y)
  imp_none : ∀ h Y, O.imp h Y = none → ∀ js x d, WongChain (tensMat C Y) (dirMat C) js x →
    dirMat C d *ᵥ x ∈ LinearMap.range (mulVecRight (tensMat C Y))
  round_spec : ∀ h Y t, 0 < h → n * h < O.trials.length →
    (t - 1) * h < rightRank (tensMat C Y) → HasBlocks (tensMat C (O.round h Y t)) t

/-- Reindexing a substitution along `ι ≃ Fin h`. -/
def reixSub {ι : Type*} {h : ℕ} (e : ι ≃ Fin h) (Y : F → Matrix ι ι K) :
    F → Matrix (Fin h) (Fin h) K :=
  fun i => (Y i).submatrix e.symm e.symm

/-- The cycle substitution `Y ⊗ I_l + α · edges(ds)` of size `h l`. -/
def cycSub {h len : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) (ds : Fin (len + 1) → F × Fin h × Fin h)
    (α : K) : F → Matrix (Fin (h * (len + 1))) (Fin (h * (len + 1))) K :=
  fun i => reixSub finProdFinEquiv (cycBase (l := len + 1) Y) i +
    α • reixSub finProdFinEquiv (cycEdges (K := K) ds) i

/-- The first trial scalar `α` with `rank M(Y₀ + α Y₁) ≥ s`. -/
def findScalar (O : NormRankOps K F) {h : ℕ} (Y₀ Y₁ : F → Matrix (Fin h) (Fin h) K) (s : ℕ) :
    Option K :=
  O.trials.find? fun α => decide (s ≤ O.rk h fun i => Y₀ i + α • Y₁ i)

/-- **The increase of the normalized rank**: the cycle substitution at the first good trial scalar.
-/
def incStep (O : NormRankOps K F) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) (len : ℕ)
    (ds : Fin (len + 1) → F × Fin h × Fin h) (s : ℕ) :
    Option (F → Matrix (Fin (h * (len + 1))) (Fin (h * (len + 1))) K) :=
  (findScalar O (reixSub finProdFinEquiv (cycBase (l := len + 1) Y))
    (reixSub finProdFinEquiv (cycEdges (K := K) ds)) s).map (cycSub Y ds)

/-- **Rounding to `t` whole blocks and size reduction**: round; while the size exceeds
`t + 1`, delete the last row and column and round again. -/
def roundDown (O : NormRankOps K F) (t : ℕ) :
    (h : ℕ) → (F → Matrix (Fin h) (Fin h) K) → SizedSubst K F
  | 0, Y => ⟨0, Y⟩
  | h + 1, Y =>
    if h + 1 ≤ t + 1 then ⟨h + 1, O.round (h + 1) Y t⟩
    else roundDown O t h fun i => (O.round (h + 1) Y t i).submatrix Fin.castSucc Fin.castSucc

/-- **One step of the algorithm for the maximum normalized rank.** `none` means stop. -/
def normRankStep (O : NormRankOps K F) : SizedSubst K F → Option (SizedSubst K F)
  | ⟨h, Y⟩ =>
    if O.rk h Y = O.rk h Y / h * h then
      match O.imp h Y with
      | none => none
      | some ⟨len, ds⟩ =>
        match incStep O Y len ds (O.rk h Y * (len + 1) + 1) with
        | none => some ⟨h, Y⟩
        | some Y' => some (roundDown O (O.rk h Y / h + 1) (h * (len + 1)) Y')
    else some (roundDown O (O.rk h Y / h + 1) h Y)

/-- The size bound for the trial list: `n (n + 1) (n (n + 1) + 1) + 1`. -/
def normRankTrialBound (n : ℕ) : ℕ := n * (n + 1) * (n * (n + 1) + 1) + 1

variable {O : NormRankOps K F} {C : F → Matrix (Fin n) (Fin n) E}

/-- Whole blocks give rank `≥ th`. -/
theorem le_rank_of_hasBlocks {h t : ℕ} {M : Matrix (Fin n × Fin h) (Fin n × Fin h) E}
    (hb : HasBlocks M t) : t * h ≤ rightRank M := by
  obtain ⟨ρ, R, S, hρ, hQ⟩ := hb
  have h1 := card_le_rightRank_of_ker _ hQ
  have h2 := rightRank_submatrix_le M (Prod.map R id) (Prod.map S id)
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  exact (Nat.mul_le_mul_right h hρ).trans (h1.trans h2)

omit [DecidableEq F] in
/-- Reindexing does not lower the rank. -/
theorem rank_le_reixSub {ι : Type*} [Fintype ι] {h : ℕ} (e : ι ≃ Fin h)
    (Y : F → Matrix ι ι K) :
    rightRank (tensMat C Y) ≤ rightRank (tensMat C (reixSub e Y)) := by
  have h1 : tensMat C Y = (tensMat C (reixSub e Y)).submatrix (Prod.map id e) (Prod.map id e) := by
    refine Matrix.ext fun p q => ?_
    simp [tensMat, reixSub]
  rw [h1]
  exact rightRank_submatrix_le _ _ _

omit [DecidableEq F] in
/-- The rank is at most `n h`. -/
theorem rank_tensMat_le {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) :
    rightRank (tensMat C Y) ≤ n * h := by
  have := rightRank_le_card (tensMat C Y)
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this

omit [Fintype F] [DecidableEq F] [Field K] [Algebra K E] in
/-- Rounding down at a size at most `t + 1` is a single rounding. -/
theorem roundDown_succ_le {t h : ℕ} (Y : F → Matrix (Fin (h + 1)) (Fin (h + 1)) K)
    (hle : h + 1 ≤ t + 1) : roundDown O t (h + 1) Y = ⟨h + 1, O.round (h + 1) Y t⟩ := by
  simp only [roundDown, hle, ↓reduceIte]

omit [Fintype F] [DecidableEq F] [Field K] [Algebra K E] in
/-- Rounding down at a size above `t + 1` deletes the last row and column and continues. -/
theorem roundDown_succ_gt {t h : ℕ} (Y : F → Matrix (Fin (h + 1)) (Fin (h + 1)) K)
    (hle : ¬ h + 1 ≤ t + 1) : roundDown O t (h + 1) Y =
      roundDown O t h fun i => (O.round (h + 1) Y t i).submatrix Fin.castSucc Fin.castSucc := by
  simp only [roundDown, hle, ↓reduceIte]

omit [DecidableEq F] in
/-- **Rounding and size reduction.** -/
theorem roundDown_spec (hO : O.Spec C) {t : ℕ} (ht : 1 ≤ t) :
    ∀ (h : ℕ) (Y : F → Matrix (Fin h) (Fin h) K), 0 < h → n * h < O.trials.length →
      (t - 1) * h < rightRank (tensMat C Y) →
      0 < (roundDown O t h Y).1 ∧ (roundDown O t h Y).1 ≤ t + 1 ∧
        t * (roundDown O t h Y).1 ≤ rightRank (tensMat C (roundDown O t h Y).2) := by
  intro h
  induction h with
  | zero => intro _ h0; omega
  | succ h ih =>
    intro Y _ hn hr
    have hb := hO.round_spec (h + 1) Y t (Nat.succ_pos h) hn hr
    by_cases hle : h + 1 ≤ t + 1
    · rw [roundDown_succ_le Y hle]
      exact ⟨Nat.succ_pos h, hle, le_rank_of_hasBlocks hb⟩
    · rw [roundDown_succ_gt Y hle]
      have hr' := rank_reduce _ hb ht (by omega)
      rw [← tensMat_dropLast] at hr'
      exact ih _ (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.le_succ h)) hn) hr'

/-- **The increase of the normalized rank.** Along an improving product of length `l`, with more
than `l · rank M(Y) + 1` trial scalars, `incStep` returns a substitution of size `hl` with rank
greater than `l · rank M(Y)`. -/
theorem incStep_spec (hO : O.Spec C) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K) {len : ℕ}
    (ds : Fin (len + 1) → F × Fin h × Fin h)
    (hds : ∃ xs, IsImpSeq (tensMat C Y) (dirMat C) xs ds)
    (hT : rightRank (tensMat C Y) * (len + 1) + 1 < O.trials.length) :
    ∃ Y', incStep O Y len ds (rightRank (tensMat C Y) * (len + 1) + 1) = some Y' ∧
      rightRank (tensMat C Y) * (len + 1) + 1 ≤ rightRank (tensMat C Y') := by
  classical
  obtain ⟨xs, h0, hs, hd⟩ := hds
  have h1 := rank_cycle_seq C Y xs ds h0 hs hd
  have hcard : O.trials.toFinset.card = O.trials.length := List.toFinset_card_of_nodup hO.nodup
  obtain ⟨α, hα, hαr⟩ := exists_good_scalar _ _ h1 O.trials.toFinset (by rw [hcard]; exact hT)
  rw [← tensMat_add_smul] at hαr
  have hαr' := hαr.trans (rank_le_reixSub finProdFinEquiv _)
  set s := rightRank (tensMat C Y) * (len + 1) + 1
  set Y₀ := reixSub finProdFinEquiv (cycBase (l := len + 1) Y)
  set Y₁ := reixSub finProdFinEquiv (cycEdges (K := K) ds)
  have hpred : ∀ β, (decide (s ≤ O.rk (h * (len + 1)) fun i => Y₀ i + β • Y₁ i) = true) ↔
      s ≤ rightRank (tensMat C (cycSub Y ds β)) := by
    intro β
    rw [decide_eq_true_iff, hO.rk_eq]
    rfl
  cases hf : findScalar O Y₀ Y₁ s with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf α (List.mem_toFinset.mp hα)
    exact this ((hpred α).mpr hαr')
  | some β =>
    refine ⟨cycSub Y ds β, ?_, ?_⟩
    · simp only [incStep]
      rw [show findScalar O (reixSub finProdFinEquiv (cycBase (l := len + 1) Y))
        (reixSub finProdFinEquiv (cycEdges (K := K) ds)) s = some β from hf]
      rfl
    · have hf' : O.trials.find? (fun α => decide (s ≤ O.rk (h * (len + 1))
          fun i => Y₀ i + α • Y₁ i)) = some β := hf
      have h2 := List.find?_some hf'
      exact (hpred β).mp h2

end Counting
