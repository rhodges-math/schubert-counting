module

public import SchubertCounting.Paper.CountingRankNormAlgoStep

/-!
# The algorithm for the maximum normalized rank

Start with the zero substitution of size one. Suppose the current size is `h ≤ t + 1` and the
rank is `th`. Along an improving product, round at size `hl` and reduce the size, with `t + 1` in
place of `t`. If the new rank exceeds the attained whole-block rank, round again for the next
integer. Each increase of the integer lower bound is strict, so after at most `r` increases we
reach full rank or a stage at which there is no improving product.

* `normRankRun O f s`: at most `f` steps from `s`; `normRankAlgo O n`: `n + 1` steps from the zero
  substitution of size one; `normRankAlgoValue O n = ⌊ρ/h⌋` at the end;
* `normRankStep_some`: a step keeps `0 < h ≤ ⌊ρ/h⌋ + 1` and raises `⌊ρ/h⌋`;
* `normRankAlgo_spec`: **correctness**: with subroutines meeting `NormRankOps.Spec` and more than
  `n (n + 1) (n (n + 1) + 1) + 1` trial scalars, the result has size `h ≤ t + 1`, rank exactly
  `th`, and no improving product.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}

/-- `⌊ρ/h⌋` for a substitution of size `h` and rank `ρ`. -/
def normRankFloor (O : NormRankOps K F) (s : SizedSubst K F) : ℕ := O.rk s.1 s.2 / s.1

/-- At most `f` steps of the algorithm from `s`. -/
def normRankRun (O : NormRankOps K F) : ℕ → SizedSubst K F → SizedSubst K F
  | 0, s => s
  | f + 1, s =>
    match normRankStep O s with
    | none => s
    | some s' => normRankRun O f s'

/-- **The algorithm for the maximum normalized rank**: `n + 1` steps from the zero substitution of
size one. -/
def normRankAlgo (O : NormRankOps K F) (n : ℕ) : SizedSubst K F :=
  normRankRun O (n + 1) ⟨1, fun _ => 0⟩

/-- The integer `t` returned by the algorithm. -/
def normRankAlgoValue (O : NormRankOps K F) (n : ℕ) : ℕ := normRankFloor O (normRankAlgo O n)

variable {O : NormRankOps K F} {C : F → Matrix (Fin n) (Fin n) E}

omit [DecidableEq F] in
/-- The integer `⌊ρ/h⌋` of a substitution is at most `n`. -/
theorem normRankFloor_le (hO : O.Spec C) (s : SizedSubst K F) : normRankFloor O s ≤ n := by
  refine Nat.div_le_of_le_mul ?_
  rw [hO.rk_eq, Nat.mul_comm]
  exact rank_tensMat_le _

/-- **A step that does not stop raises `⌊ρ/h⌋`.** -/
theorem normRankStep_some (hO : O.Spec C) (hB : normRankTrialBound n < O.trials.length) {h : ℕ}
    (Y : F → Matrix (Fin h) (Fin h) K) (hh : 0 < h) (hht : h ≤ O.rk h Y / h + 1)
    {s' : SizedSubst K F} (hs : normRankStep O ⟨h, Y⟩ = some s') :
    0 < s'.1 ∧ s'.1 ≤ normRankFloor O s' + 1 ∧ O.rk h Y / h + 1 ≤ normRankFloor O s' := by
  dsimp only [normRankStep] at hs
  set ρ := O.rk h Y with hρdef
  set t := ρ / h with htdef
  have hρ : ρ = rightRank (tensMat C Y) := hO.rk_eq h Y
  have htn : t ≤ n := normRankFloor_le hO ⟨h, Y⟩
  have hhn : h ≤ n + 1 := by omega
  have hnh : n * h ≤ n * (n + 1) := Nat.mul_le_mul_left n hhn
  have hρn : ρ ≤ n * h := hρ ▸ rank_tensMat_le Y
  have hB' : n * (n + 1) * (n * (n + 1) + 1) + 1 < O.trials.length := hB
  have hB'' : n * (n + 1) ≤ n * (n + 1) * (n * (n + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have htd : t * h ≤ ρ := Nat.div_mul_le_self ρ h
  have post : ∀ (h' : ℕ) (Y' : F → Matrix (Fin h') (Fin h') K), 0 < h' →
      n * h' < O.trials.length → t * h' < rightRank (tensMat C Y') →
      s' = roundDown O (t + 1) h' Y' →
      0 < s'.1 ∧ s'.1 ≤ normRankFloor O s' + 1 ∧ t + 1 ≤ normRankFloor O s' := by
    intro h' Y' hpos hn hr hs'
    obtain ⟨h1, h2, h3⟩ := roundDown_spec hO (t := t + 1) (by omega) h' Y' hpos hn
      (by rw [Nat.add_sub_cancel]; exact hr)
    rw [← hs'] at h1 h2 h3
    have h4 : t + 1 ≤ normRankFloor O s' := by
      rw [normRankFloor, Nat.le_div_iff_mul_le h1, hO.rk_eq]
      exact h3
    exact ⟨h1, by omega, h4⟩
  split_ifs at hs with hdiv
  · cases hI : O.imp h Y with
    | none =>
      rw [hI] at hs
      exact absurd hs (by simp)
    | some p =>
      obtain ⟨len, ds⟩ := p
      rw [hI] at hs
      dsimp only at hs
      obtain ⟨hds, hlen⟩ := hO.imp_some h Y len ds hI
      rw [← hρ] at hlen
      have hρ' : ρ ≤ n * (n + 1) := hρn.trans hnh
      have hl' : len + 1 ≤ n * (n + 1) + 1 := by omega
      have hmul := Nat.mul_le_mul hρ' hl'
      obtain ⟨Y', hY', hr'⟩ := incStep_spec hO Y ds hds (by rw [← hρ]; omega)
      rw [← hρ] at hY' hr'
      rw [hY'] at hs
      have hs' := (Option.some.inj hs).symm
      refine post _ Y' (Nat.mul_pos hh (Nat.succ_pos len)) ?_ ?_ hs'
      · rw [← Nat.mul_assoc]
        have := Nat.mul_le_mul hnh hl'
        omega
      · rw [← Nat.mul_assoc, ← hdiv]
        omega
  · have hs' := (Option.some.inj hs).symm
    refine post h Y hh (by omega) ?_ hs'
    rw [← hρ]
    omega

/-- **A stop**: the rank is `⌊ρ/h⌋ h` and there is no improving product. -/
theorem normRankStep_none (hO : O.Spec C) {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K)
    (hs : normRankStep O ⟨h, Y⟩ = none) :
    rightRank (tensMat C Y) = O.rk h Y / h * h ∧
      ∀ js x d, WongChain (tensMat C Y) (dirMat C) js x →
        dirMat C d *ᵥ x ∈ LinearMap.range (mulVecRight (tensMat C Y)) := by
  dsimp only [normRankStep] at hs
  split_ifs at hs with hdiv
  · cases hI : O.imp h Y with
    | none => exact ⟨(hO.rk_eq h Y) ▸ hdiv, hO.imp_none h Y hI⟩
    | some p =>
      obtain ⟨len, ds⟩ := p
      rw [hI] at hs
      cases hY : incStep O Y len ds (O.rk h Y * (len + 1) + 1) <;> simp [hY] at hs

/-- **The loop.** -/
theorem normRankRun_spec (hO : O.Spec C) (hB : normRankTrialBound n < O.trials.length) :
    ∀ (f : ℕ) (s : SizedSubst K F), 0 < s.1 → s.1 ≤ normRankFloor O s + 1 →
      n < f + normRankFloor O s →
      0 < (normRankRun O f s).1 ∧ (normRankRun O f s).1 ≤ normRankFloor O (normRankRun O f s) + 1 ∧
        normRankStep O (normRankRun O f s) = none := by
  intro f
  induction f with
  | zero =>
    intro s _ _ hf
    have := normRankFloor_le hO s
    omega
  | succ f ih =>
    rintro ⟨h, Y⟩ hh hht hf
    cases hst : normRankStep O ⟨h, Y⟩ with
    | none =>
      have e : normRankRun O (f + 1) ⟨h, Y⟩ = ⟨h, Y⟩ := by simp only [normRankRun, hst]
      rw [e]
      exact ⟨hh, hht, hst⟩
    | some s' =>
      have e : normRankRun O (f + 1) ⟨h, Y⟩ = normRankRun O f s' := by simp only [normRankRun, hst]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := normRankStep_some hO hB Y hh hht hst
      exact ih s' h1 h2 (by simp only [normRankFloor] at hf h3 ⊢; omega)

/-- **Correctness of the algorithm for the maximum normalized rank.** -/
theorem normRankAlgo_spec (hO : O.Spec C) (hB : normRankTrialBound n < O.trials.length) :
    0 < (normRankAlgo O n).1 ∧ (normRankAlgo O n).1 ≤ normRankAlgoValue O n + 1 ∧
      rightRank (tensMat C (normRankAlgo O n).2) = normRankAlgoValue O n * (normRankAlgo O n).1 ∧
      ∀ js x d, WongChain (tensMat C (normRankAlgo O n).2) (dirMat C) js x →
        dirMat C d *ᵥ x ∈ LinearMap.range (mulVecRight (tensMat C (normRankAlgo O n).2)) := by
  obtain ⟨h1, h2, h3⟩ := normRankRun_spec hO hB (n + 1) ⟨1, fun _ => 0⟩ one_pos
    (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))
  obtain ⟨h4, h5⟩ := normRankStep_none hO (normRankAlgo O n).2 h3
  exact ⟨h1, h2, h4, h5⟩

end Counting
