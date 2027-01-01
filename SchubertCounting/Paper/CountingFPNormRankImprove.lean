module

public import SchubertCounting.Paper.CountingFPImpRunSpec
public import SchubertCounting.Paper.CountingFPNormRankCycleCode

/-!
# The code of the first improving sequence

The chain search stores its product in order of application. This is also the order
used by the cycle substitution.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra LinearProgramming SkewFP

private theorem impRun_ne_some_nil {J : Type*} (dirs : List J) (ti : List J → J → Bool)
    (te : List (List J) → List J → J → Bool) (k : ℕ) (Rs : List (List J)) :
    impRun dirs ti te k Rs ≠ some [] := by
  induction k generalizing Rs with
  | zero => simp [impRun]
  | succ k ih =>
    rw [impRun]
    rcases impStep_cases dirs ti te Rs with
      ⟨js, _, j, hj, _⟩ | ⟨js, _, j, hj, _, _⟩ | ⟨hj, _⟩
    · rw [hj]
      simp
    · simpa only [hj] using ih (Rs ++ [j :: js])
    · simp [hj]

private theorem cycleWord_seqOf {e h : ℕ} (j : Direction e h) (js : List (Direction e h)) :
    cycleWord (fun p : Fin (js.length + 1) => (j :: js).reverse.getD p j) =
      chainWord (j :: js) := by
  apply List.ext_getElem
  · simp [cycleWord, chainWord]
  · intro i hi _
    simp only [cycleWord, chainWord, List.getElem_ofFn, List.getElem_map,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa [cycleWord] using hi)]
    rfl

variable {F : FieldCode} {G D : List Bool → ℕ}
  (O : CanonOps F G D) (z : List Bool) {e m n h : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  {B : NormRankOps (F.K z) (Fin e)} (hB : B.Spec C)
  (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))

include h₁ h₂ hC hB in
/-- A successful search returns the coded cycle directions of the mathematical subroutine. -/
theorem impRunS_eq_normImp
    (hD : ∀ r ≤ n * h + 2, let H := (r * (n * h + 2) + 1) * h;
      widthD (G z) (e * (m * H) + n * H) ≤ D z) :
    impRunS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y) e m n h =
      ((withImpNormRank n B (impDirections e)).imp h Y).elim []
        (fun ds => wordCode (e * (h * h)) (n * h + 2) (cycleWord ds.2)) := by
  rw [impRunS_eq O z sys Qi h₁ h₂ C hC hB Y hD]
  let dirs := impDirections e h
  let ti := fun js j => testImproving B Y (js.length + 2) js j
  let te := fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j
  change (impRun dirs ti te (n * h + 1) [[]]).elim [] _ =
    ((impRun dirs ti te (n * h + 1) [[]]).bind seqOf).elim [] _
  cases he : impRun dirs ti te (n * h + 1) [[]] with
  | none => rfl
  | some js =>
    cases js with
    | nil => exact False.elim (impRun_ne_some_nil dirs ti te _ _ he)
    | cons j js =>
      simp only [Option.elim_some, Option.bind_some, seqOf, cycleWord_seqOf]

end FPNormRank

end Counting

