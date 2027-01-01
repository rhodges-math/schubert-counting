module

public import SchubertCounting.Paper.CountingFPImpStepSpec
public import SchubertCounting.Paper.CountingFPImpStateFP

/-!
# Correctness of the coded improving-product search

Retaining a chain increases the dimension of the retained span. This bounds both the number
of chains and their lengths, so every step operates within the widths of the codes.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module FPLinearAlgebra LinearProgramming SkewFP CanonFP

private def impAdvance {J : Type*} (dirs : List J) (ti : List J → J → Bool)
    (te : List (List J) → List J → J → Bool) : ImpState J → ImpState J
  | some (Sum.inr Rs) => impStep dirs ti te Rs
  | s => s

private def impStateResult {J : Type*} : ImpState J → Option (List J)
  | some (Sum.inl js) => some js
  | _ => none

private theorem loopN_const_succ {α : Type*} (f : α → α) (k : ℕ) (s : α) :
    loopN (fun _ => f) (k + 1) s = loopN (fun _ => f) k (f s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private theorem loopN_const_fixed {α : Type*} (f : α → α) {s : α} (hs : f s = s) (k : ℕ) :
    loopN (fun _ => f) k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [loopN_succ, ih, hs]

private theorem impStateResult_loopN {J : Type*} (dirs : List J) (ti : List J → J → Bool)
    (te : List (List J) → List J → J → Bool) (k : ℕ) (Rs : List (List J)) :
    impStateResult (loopN (fun _ => impAdvance dirs ti te) k (some (Sum.inr Rs))) =
      impRun dirs ti te k Rs := by
  induction k generalizing Rs with
  | zero => rfl
  | succ k ih =>
    rw [loopN_const_succ, impAdvance, impRun]
    cases hc : impStep dirs ti te Rs with
    | none => exact congrArg impStateResult (loopN_const_fixed _ (s := none) rfl k)
    | some s =>
      cases s with
      | inl js => exact congrArg impStateResult (loopN_const_fixed _ (s := some (Sum.inl js)) rfl k)
      | inr Rs' => exact ih Rs'

private theorem readImpWordS_result {e h N : ℕ} (s : ImpState (Direction e h)) :
    readImpWordS (e * (h * h)) N (impStateEnc e h N s) =
      (impStateResult s).elim [] (fun js => wordCode (e * (h * h)) N (chainWord js)) := by
  rw [readImpWordS_impStateEnc]
  rcases s with _ | (js | Rs) <;> rfl

section Invariant

variable {E K F : Type*} [DivisionRing E] [Field K] [Algebra K E] [Fintype F]
  [DecidableEq F] {n h : ℕ}
  (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix (Fin h) (Fin h) K)
  {B : NormRankOps K F} (hB : B.Spec C)

private def impStateInv : ImpState (F × Fin h × Fin h) → Prop
  | some (Sum.inr Rs) => ImpInv (tensMat C Y) (dirMat C) Rs
  | _ => True

include hB in
private theorem impStateInv_advance (dirs : List (F × Fin h × Fin h)) (hdirs : ∀ j, j ∈ dirs)
    (s : ImpState (F × Fin h × Fin h)) (hs : impStateInv C Y s) :
    impStateInv C Y (impAdvance dirs (fun js j => testImproving B Y (js.length + 2) js j)
      (fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j) s) := by
  rcases s with _ | (js | Rs)
  · trivial
  · trivial
  · let ti := fun js j => testImproving B Y (List.length js + 2) js j
    let te := fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j
    change ImpInv (tensMat C Y) (dirMat C) Rs at hs
    change impStateInv C Y (impStep dirs ti te Rs)
    rcases impStep_cases dirs ti te Rs with
      ⟨js, hjs, j, he, _⟩ | ⟨js, hjs, j, he, hn, ht⟩ | ⟨he, _⟩
    · rw [he]; trivial
    · rw [he]
      exact hs.extend (tensMat C Y) (dirMat C) hjs
        ((testRetain_iff hB Y hs.nil_mem
          (fun p hp => length_lt_chainSlotCount (List.mem_cons_of_mem _ hp))
          (length_lt_chainSlotCount List.mem_cons_self) j (hn js hjs j (hdirs j))).1 ht)
    · rw [he]; trivial

end Invariant

variable {F : FieldCode} {G D : List Bool → ℕ}
  (O : CanonOps F G D (fun _ _ => 0)) (z : List Bool) {e m n h : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  {B : NormRankOps (F.K z) (Fin e)} (hB : B.Spec C)
  (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))

include h₁ h₂ hC hB in
/-- **The coded search computes the improving-product search.** A returned direction list is coded
in application order. The empty result means the search found no improving product. -/
theorem impRunS_eq
    (hD : ∀ r ≤ n * h + 2, let H := (r * (n * h + 2) + 1) * h;
      widthD (G z) (e * (m * H) + n * H) ≤ D z) :
    impRunS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y) e m n h =
      (impRun (impDirections e h) (fun js j => testImproving B Y (js.length + 2) js j)
        (fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j) (n * h + 1) [[]]).elim
        [] (fun js => wordCode (e * (h * h)) (n * h + 2) (chainWord js)) := by
  let N := n * h + 2
  let σs := sysListCode F z (G z) m n sys
  let ys := subCode F z e h Y
  let dirs := impDirections e h
  let ti := fun js j => testImproving B Y (List.length js + 2) js j
  let te := fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j
  let step := impAdvance dirs ti te
  let codeStep := fun state => impStepS O z σs ys state e m n h N
  let ini : ImpState (Direction e h) := some (Sum.inr [[]])
  have hInv (k : ℕ) : impStateInv C Y (loopN (fun _ => step) k ini) :=
    loopN_induction _ _ _ k (impInv_init _ _) fun _ _ s hs =>
      impStateInv_advance C Y hB dirs (fun _ => mem_impDirections _) s hs
  have hstep (s : ImpState (Direction e h)) (hs : impStateInv C Y s) :
      codeStep (impStateEnc e h N s) = impStateEnc e h N (step s) := by
    rcases s with _ | (js | Rs)
    · exact impStepS_stop O z σs ys _ e m n h N (by simp [impStateEnc, uval_packImpState])
    · exact impStepS_stop O z σs ys _ e m n h N (by simp [impStateEnc, uval_packImpState])
    · change ImpInv (tensMat C Y) (dirMat C) Rs at hs
      have hd := (Submodule.finrank_le (retSpan (tensMat C Y) (dirMat C) Rs)).trans
        finrank_columns.le
      have hI := hs.dim_le
      have hr := rightRank_add_rightNullity (tensMat C Y)
      simp only [Fintype.card_prod, Fintype.card_fin] at hd hr
      refine impStepS_eq O z sys Qi h₁ h₂ C hC hB Y Rs (by dsimp [N]; omega) hs.nil_mem ?_ hD
      intro js hj
      have := hs.length_le (tensMat C Y) (dirMat C) hj
      dsimp [N]
      omega
  have hloop := loopN_semiconj (impStateEnc e h N) (fun _ => codeStep) (fun _ => step) ini
    (n * h + 1) (fun i _ => hstep _ (hInv i))
  change readImpWordS (e * (h * h)) N (loopN (fun _ => codeStep) (n * h + 1)
    (initImpStateS e h N)) = _
  rw [initImpStateS_eq e h N (by dsimp [N]; omega), hloop, readImpWordS_result,
    impStateResult_loopN]

end FPNormRank

end Counting
