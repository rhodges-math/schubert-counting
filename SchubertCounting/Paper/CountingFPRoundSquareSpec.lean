module

public import SchubertCounting.Paper.CountingFPRoundSquareCode
public import SchubertCounting.Paper.CountingFPRoundTrials
public import SchubertCounting.Paper.CountingFPRoundAffine

/-!
# Correctness of the whole-block search

Each successful trial gives an invertible square over the cyclic division ring. The
Schur-complement extension and the specialization bound guarantee a next successful trial.
-/

@[expose] public section

namespace Counting.FPNormRank

open SkewFields Matrix FPLinearAlgebra LinearProgramming SkewFP

/-- The state stores the rows and columns of the selected square in order. -/
def roundSqMatches {n k : ℕ} (W : ℕ) (s : List Bool) (R S : Fin k → Fin n) : Prop :=
  (∀ i : Fin k, roundSqRead W s (2 * i.val) = (R i).val) ∧
    ∀ i : Fin k, roundSqRead W s (2 * i.val + 1) = (S i).val

private theorem candidate_matches {n T t k v : ℕ} {s : List Bool} {R S : Fin k → Fin n}
    (hRS : roundSqMatches (n + T) s R S) (hk : k < t) (hv : v < n * n * T)
    (i j : Fin n) (hi : v / T / n = i.val) (hj : v / T % n = j.val) :
    roundSqMatches (n + T) (roundSqCandidate n T t k s v) (Fin.snoc R i) (Fin.snoc S j) := by
  constructor
  · intro a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [Fin.val_last, Fin.snoc_last]
      rw [roundSqCandidate_read s hv (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl, hi]
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
      rw [roundSqCandidate_read s hv (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hRS.1 b]
  · intro a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [Fin.val_last, Fin.snoc_last]
      rw [roundSqCandidate_read s hv (by omega), ite_eq_right (by omega), ite_eq_left rfl, hj]
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
      rw [roundSqCandidate_read s hv (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hRS.2 b]

private theorem candidate_scalar {n T t k v : ℕ} (s : List Bool) (hv : v < n * n * T) :
    roundSqRead (n + T) (roundSqCandidate n T t k s v) (2 * t) = v % T := by
  rw [roundSqCandidate_read s hv (by omega), ite_eq_left rfl]

/-- The square search produces a full-rank specialization on the requested block rows and
columns. -/
theorem roundSqRunS_spec {A E L ι : Type*} [DivisionRing A] [DivisionRing E] [Field L]
    [Algebra L E] [DecidableEq L] [Fintype ι] [DecidableEq ι] {n T t : ℕ}
    (f : A →+* Matrix ι ι (Laur E)) (M : Matrix (Fin n) (Fin n) A)
    (P₀ P₁ : Matrix (Fin n × ι) (Fin n × ι) E) (hM : flatMat (M.map f) = affZ P₀ P₁)
    (a : ℕ → L) (ha : Set.InjOn a (Set.Iio T)) (hT : n * Fintype.card ι < T)
    (hι : 0 < Fintype.card ι) (ht : t ≤ n)
    (hRank : (t - 1) * Fintype.card ι < rightRank (P₀ + P₁))
    (test : ℕ → List Bool → Bool)
    (hTest : ∀ {k s} (R S : Fin k → Fin n), k ≤ t → roundSqMatches (n + T) s R S →
      (test k s = true ↔ k * Fintype.card ι ≤ rightRank
        (wholeSub (P₀ + a (roundSqRead (n + T) s (2 * t)) • P₁) R S))) :
    let s := roundSqRunS n T t test
    ∃ R S : Fin t → Fin n, roundSqMatches (n + T) s R S ∧
      t * Fintype.card ι ≤ rightRank
        (wholeSub (P₀ + a (roundSqRead (n + T) s (2 * t)) • P₁) R S) := by
  let run := fun k => loopN (fun i s => roundSqStep n T t i test s) k
    (List.replicate ((2 * t + 1) * (n + T)) false)
  have hrun (k : ℕ) (hk : k ≤ t) :
      ∃ R S : Fin k → Fin n, roundSqMatches (n + T) (run k) R S ∧
        k * Fintype.card ι ≤ rightRank
          (wholeSub (P₀ + a (roundSqRead (n + T) (run k) (2 * t)) • P₁) R S) := by
    induction k with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, by simp⟩
    | succ k ih =>
      obtain ⟨R, S, hRS, h⟩ := ih (by omega)
      have hU := isUnit_of_round_trial f M P₀ P₁ hM R S hι h
      obtain ⟨i, j, α, hα, hr⟩ := exists_round_pivot_trial f M P₀ P₁ hM R S (by omega) ht
        hRank hU (roundTrialSet a T) (by rwa [roundTrialSet_card ha])
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hα
      have hl' := Finset.mem_range.mp hl
      let v := (i.val * n + j.val) * T + l
      have hv : v < n * n * T := mk_lt_mul (mk_lt_mul i.isLt j.isLt) hl'
      have e₁ := FieldCode.div_mod_pos (a := i.val * n + j.val) hl'
      have e₂ := FieldCode.div_mod_pos (a := i.val) j.isLt
      let pass := fun w => test (k + 1) (roundSqCandidate n T t k (run k) w) = true
      have hp : pass v := by
        have hm := candidate_matches hRS (show k < t by omega) hv i j
          (by rw [show v / T = _ from e₁.1, e₂.1])
          (by rw [show v / T = _ from e₁.1, e₂.2])
        apply (hTest _ _ hk hm).mpr
        rwa [candidate_scalar _ hv, show v % T = l from e₁.2]
      let w := firstIdx pass (n * n * T)
      have hw : w < n * n * T := firstIdx_lt_iff.mpr ⟨v, hv, hp⟩
      have hd : w / T < n * n := div_lt_of_lt_mul' hw
      let i' : Fin n := ⟨w / T / n, div_lt_of_lt_mul' hd⟩
      let j' : Fin n := ⟨w / T % n, mod_lt_of_lt_mul' hd⟩
      have hs := candidate_matches hRS (show k < t by omega) hw i' j' rfl rfl
      change ∃ R' S', roundSqMatches (n + T) (roundSqCandidate n T t k (run k) w) R' S' ∧ _
      exact ⟨Fin.snoc R i', Fin.snoc S j', hs, (hTest _ _ hk hs).mp (firstIdx_spec hw)⟩
  exact hrun t le_rfl

end Counting.FPNormRank
