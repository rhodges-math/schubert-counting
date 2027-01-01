module

public import SchubertCounting.Paper.CountingFPNormRankStepCode
public import SchubertCounting.Paper.CountingFPNormRankImprove
public import SchubertCounting.Paper.CountingRankNormAlgoRun

/-!
# Correctness of the coded rank step

An admissible state has positive tensor size at most the attained whole-block rank
plus one. The cycle and the chain rank queries fit within the explicit polynomial
size bounds. Every increase uses the same trial and rounding as the mathematical step.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra LinearProgramming SkewFP CanonFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- Pack the dependent tensor size and substitution in one state. -/
def packSizedSubst (F : FieldCode) (z : List Bool) {e : ℕ} (U : ℕ)
    (s : SizedSubst (F.K z) (Fin e)) : List Bool :=
  packSubS F z e U s.1 (subCode F z e s.1 s.2)

variable (O : CanonOps F G D) (z : List Bool) {e m n r : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  {B : NormRankOps (F.K z) (Fin e)} (hB : B.Spec C)
  (ts : Fin r → F.K z) (hts : B.trials = List.ofFn ts)
  {R : ℕ → List Bool → ℕ → List Bool}
  (hR : NormRoundRel F z (U := algoCapacity n) C B R)
  (hD : ∀ h ≤ algoQueryCap n, widthD (G z) (e * (m * h) + n * h) ≤ D z)

include h₁ h₂ hC hB hts hR hD in
/-- The coded step computes the mathematical rank step, with a stop represented by a fixed point. -/
theorem normRankStepS_eq {h : ℕ} (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) (hh : 0 < h)
    (hcur : h ≤ normRankFloor (withImpNormRank n B (impDirections e)) ⟨h, Y⟩ + 1)
    (hBnd : normRankTrialBound n < r) :
    let A := withImpNormRank n B (impDirections e)
    let U := algoCapacity n
    let out := (normRankStep A ⟨h, Y⟩).getD ⟨h, Y⟩
    normRankStepS O z (sysListCode F z (G z) m n sys) (trialsCode F z ts) R e m n U r
      (packSubS F z e U h (subCode F z e h Y)) =
        packSizedSubst F z U out := by
  let A := withImpNormRank n B (impDirections e)
  let U := algoCapacity n
  let ss := sysListCode F z (G z) m n sys
  let rho := A.rk h Y
  let t := rho / h
  have hA : A.Spec C := withImpNormRank_spec hB fun _ d => mem_impDirections d
  have hts' : A.trials = List.ofFn ts := hts
  have htlen : A.trials.length = r := hts' ▸ List.length_ofFn
  have hR' : NormRoundRel F z (U := U) C A R := hR
  have htn : t ≤ n := normRankFloor_le hA ⟨h, Y⟩
  have hhn : h ≤ n + 1 := by
    change h ≤ t + 1 at hcur
    omega
  have hU : h ≤ U := hhn.trans (le_algoCapacity n)
  have hn : n * h ≤ n * (n + 1) := Nat.mul_le_mul_left n hhn
  have hrho : rho ≤ n * h := by
    change A.rk h Y ≤ n * h
    rw [hA.rk_eq]
    exact rank_tensMat_le Y
  have htrial : n * (n + 1) ≤ normRankTrialBound n :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
  have heq {k : ℕ} (hk : k ≤ U) (X : Fin e → Matrix (Fin k) (Fin k) (F.K z)) :
      normRankS O z ss e m n k (subCode F z e k X) = A.rk k X :=
    (normRankS_eq O z sys Qi h₁ h₂ C hC X (hD _ (hk.trans (le_max_left _ _)))).trans
      (hA.rk_eq k X).symm
  change normRankStepS O z ss (trialsCode F z ts) R e m n U r
    (packSubS F z e U h (subCode F z e h Y)) =
      packSizedSubst F z U ((normRankStep A ⟨h, Y⟩).getD ⟨h, Y⟩)
  simp only [normRankStepS, subSizeS_pack F z e U h _ hU, subDataS_pack F z hU Y, heq hU Y]
  by_cases hwhole : rho = t * h
  · have hwhole' : A.rk h Y = A.rk h Y / h * h := hwhole
    have hpath := impRunS_eq_normImp O z sys Qi h₁ h₂ C hC hB Y
      (fun j hj => hD _ (le_algoQueryCap hhn hj))
    change impRunS O z ss (subCode F z e h Y) e m n h = _ at hpath
    change _ = (A.imp h Y).elim [] _ at hpath
    simp only [ite_eq_left hwhole', hpath]
    cases hI : A.imp h Y with
    | none =>
      have hM : normRankStep A ⟨h, Y⟩ = none := by
        dsimp only [normRankStep]
        rw [ite_eq_left hwhole', hI]
      rw [hM]
      rfl
    | some p =>
      obtain ⟨len, ds⟩ := p
      obtain ⟨hds, hlen⟩ := hA.imp_some h Y len ds hI
      have hlenr : len ≤ rho := by
        change len ≤ A.rk h Y
        rw [hA.rk_eq]
        exact hlen
      have hlenN : len + 1 ≤ n * h + 2 := by omega
      have hlenC : len + 1 ≤ n * (n + 1) + 1 := by omega
      have hcyc : h * (len + 1) ≤ U := Nat.mul_le_mul hhn hlenC
      let path := wordCode (e * (h * h)) (n * h + 2) (cycleWord ds)
      have hplen : wlenS (e * (h * h)) (n * h + 2) path = len + 1 := by
        have hlen' : (cycleWord ds).length = len + 1 := by simp [cycleWord]
        exact (wlenS_wordCode _ (hlen'.trans_le hlenN)).trans hlen'
      have hne : path ≠ [] := by
        intro he
        have hl := congrArg List.length he
        dsimp only [path, List.length_nil] at hl
        rw [length_wordCode] at hl
        have hp : 0 < (n * h + 2) * (2 * (e * (h * h)) + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      let s := rho * (len + 1) + 1
      let i := cycleTrialS O z ss (subCode F z e h Y) path (trialsCode F z ts) e m n h
        (n * h + 2) s r
      have hst : s < A.trials.length := by
        have he : s ≤ normRankTrialBound n := Nat.add_le_add_right
          (Nat.mul_le_mul (hrho.trans hn) hlenC) 1
        omega
      have hincr := incStep_eq_cycleTrialS O z ss A Y ds ts hts' hlenN s
        (fun alpha => heq hcyc (cycSub Y ds alpha))
      change incStep A Y len ds s = (if hi : i < r then some (cycSub Y ds (ts ⟨i, hi⟩)) else none)
        at hincr
      have hst' : rightRank (tensMat C Y) * (len + 1) + 1 < A.trials.length := by
        change A.rk h Y * (len + 1) + 1 < A.trials.length at hst
        rwa [hA.rk_eq] at hst
      obtain ⟨Y', hgood, hrank⟩ := incStep_spec hA Y ds hds hst'
      rw [← hA.rk_eq h Y] at hgood hrank
      change incStep A Y len ds s = some Y' at hgood
      have hi : i < r := by
        by_contra hnot
        rw [hincr, dite_eq_right hnot] at hgood
        cases hgood
      have hY' := Option.some.inj (hgood.symm.trans (hincr.trans (dite_eq_left hi)))
      subst Y'
      have hnr : n * (h * (len + 1)) < A.trials.length := by
        rw [← Nat.mul_assoc]
        have he := Nat.mul_le_mul hn hlenC
        change n * (n + 1) * (n * (n + 1) + 1) + 1 < r at hBnd
        omega
      have hRank : (t + 1 - 1) * (h * (len + 1)) <
          rightRank (tensMat C (cycSub Y ds (ts ⟨i, hi⟩))) := by
        rw [Nat.add_sub_cancel, ← Nat.mul_assoc, ← hwhole]
        exact Nat.lt_of_succ_le hrank
      have hred := roundDownS_eq F z hA hR' (t := t + 1) (Nat.succ_pos _) _ _
        hcyc (Nat.mul_pos hh (Nat.succ_pos _)) hnr hRank
      let incCode (l : ℕ) :=
        let j := cycleTrialS O z ss (subCode F z e h Y) path (trialsCode F z ts) e m n h
          (n * h + 2) (rho * l + 1) r
        if j < r then
          roundDownS F z R e U (t + 1) (h * l)
            (cycleSubS F z (subCode F z e h Y) path
              (blockOf (F.w z) (trialsCode F z ts) j) e h (n * h + 2))
        else packSubS F z e U h (subCode F z e h Y)
      change (if path = [] then packSubS F z e U h (subCode F z e h Y)
        else incCode (wlenS (e * (h * h)) (n * h + 2) path)) = _
      rw [ite_eq_right hne, hplen]
      change (if i < r then _ else _) = _
      rw [ite_eq_left hi, blockOf_trialsCode z ts hi, cycleSubS_eq F z Y ds hlenN]
      have hg : incStep A Y len ds (A.rk h Y * (len + 1) + 1) =
          some (cycSub Y ds (ts ⟨i, hi⟩)) := hgood
      have hM : normRankStep A ⟨h, Y⟩ = some (roundDown A (t + 1) (h * (len + 1))
          (cycSub Y ds (ts ⟨i, hi⟩))) := by
        dsimp only [normRankStep]
        rw [ite_eq_left hwhole', hI]
        dsimp only
        rw [hg]
      rw [hM]
      exact hred
  · have hn' : n * h < A.trials.length := by omega
    have hRank : (t + 1 - 1) * h < rightRank (tensMat C Y) := by
      rw [Nat.add_sub_cancel, ← hA.rk_eq h Y]
      have he := Nat.div_mul_le_self rho h
      change t * h < rho
      change t * h ≤ rho at he
      omega
    have hnw : A.rk h Y ≠ A.rk h Y / h * h := hwhole
    have hM : normRankStep A ⟨h, Y⟩ = some (roundDown A (t + 1) h Y) := by
      dsimp only [normRankStep]
      rw [ite_eq_right hnw]
    simp only [ite_eq_right hnw, hM, Option.getD_some]
    exact roundDownS_eq F z hA hR' (t := t + 1) (Nat.succ_pos _) h Y hU hh hn' hRank

end FPNormRank

end Counting

