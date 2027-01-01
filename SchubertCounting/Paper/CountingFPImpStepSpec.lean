module

public import SchubertCounting.Paper.CountingFPImpScan

/-!
# Correctness of a coded improving-product step

The numerical scans return the same pairs as the scans of the retained chain lists.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra LinearProgramming SkewFP CanonFP

variable {F : FieldCode} {G D : List Bool → ℕ}
  (O : CanonOps F G D (fun _ _ => 0)) (z : List Bool) {e m n h N : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  {B : NormRankOps (F.K z) (Fin e)} (hB : B.Spec C)
  (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))

include h₁ h₂ hC hB in
/-- **One coded step implements the improving-product search step.** -/
theorem impStepS_eq (Rs : List (List (Direction e h))) (hRs : Rs.length < N)
    (hnil : [] ∈ Rs) (hN : ∀ p ∈ Rs, p.length + 1 < N)
    (hD : ∀ r ≤ N, let H := (r * N + 1) * h; widthD (G z) (e * (m * H) + n * H) ≤ D z) :
    impStepS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y)
      (impStateEnc e h N (some (Sum.inr Rs))) e m n h N =
      impStateEnc e h N (impStep (impDirections e h)
        (fun js j => testImproving B Y (js.length + 2) js j)
        (fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j) Rs) := by
  let g := e * (h * h)
  let rows := listCode g N (Rs.map chainWord)
  let s := sysListCode F z (G z) m n sys
  let ys := subCode F z e h Y
  let p := fun js j => testImproving B Y (List.length js + 2) js j
  let q := fun Rs js j => testRetain B Y (chainSlotCount (js :: Rs)) Rs js j
  let t := fun i => testImprovingS O z s ys (wordAt g N rows (i / g)) e m n h N (2 * (i % g))
  let u := fun i => testRetainS O z s ys rows (wordAt g N rows (i / g)) e m n h N (2 * (i % g))
  let k := firstIdx (fun i => t i = true) (Rs.length * g)
  let l := firstIdx (fun i => u i = true) (Rs.length * g)
  have hlen : uval rows = Rs.length := by
    rw [show rows = listCode g N (Rs.map chainWord) from rfl,
      uval_listCode _ (by simpa using hRs.le), List.length_map]
  have hfirst : firstImprovingS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y)
      rows e m n h N = k := by
    simp [firstImprovingS, k, t, hlen, g, s, ys]
  have hnext : firstRetainS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y)
      rows e m n h N = l := by
    simp [firstRetainS, l, u, hlen, g, s, ys]
  have htag : uval (impStateEnc e h N (some (Sum.inr Rs))) = 0 :=
    uval_packImpState _ _ _ _ (by decide)
  have hr : (impStateEnc e h N (some (Sum.inr Rs))).drop 3 = rows :=
    drop_impStateEnc_retained Rs hRs.le
  have hsize (i : ℕ) (hi : i < Rs.length * g) : (impCandidate Rs ⟨i, hi⟩).1.length + 1 < N := by
    rw [impCandidate_mk]
    exact hN _ (List.get_mem _ _)
  have h1 : 1 ≤ N := by omega
  have hD₁ : let H := (N + 1) * h; widthD (G z) (e * (m * H) + n * H) ≤ D z := by
    simpa only [Nat.one_mul] using hD 1 h1
  have ht (i : ℕ) (hi : i < Rs.length * g) :
      t i = true ↔ p (impCandidate Rs ⟨i, hi⟩).1 (impCandidate Rs ⟨i, hi⟩).2 = true := by
    dsimp only [t, p, rows, s, ys]
    rw [wordAt_impCandidate Rs hRs.le hi, ← letIdx_impCandidate Rs hi,
      testImprovingS_iff O z sys Qi h₁ h₂ C hC Y (hsize i hi) hD₁,
      testImproving_iff hB Y (N := (impCandidate Rs ⟨i, hi⟩).1.length + 2)
        (js := (impCandidate Rs ⟨i, hi⟩).1) (by omega) (impCandidate Rs ⟨i, hi⟩).2]
  have hw (i : ℕ) (hi : i < Rs.length * g) :
      appS g N (wordAt g N rows (i / g)) (2 * (i % g)) =
        wordCode g N (chainWord ((impCandidate Rs ⟨i, hi⟩).2 :: (impCandidate Rs ⟨i, hi⟩).1)) := by
    have hlen' : (chainWord (impCandidate Rs ⟨i, hi⟩).1).length < N := by
      simp only [chainWord, List.length_map, List.length_reverse]
      have := hsize i hi
      omega
    dsimp only [rows]
    rw [wordAt_impCandidate Rs hRs.le hi, ← letIdx_impCandidate Rs hi,
      appS_wordCode _ hlen' (letIdx_lt _), letOf_letIdx, ← chainWord_cons]
  simp only [impStepS, htag, eq_self, ite_true, hr, hfirst, hnext, hlen]
  change (if k < Rs.length * g then
      packImpState g N 1 (appS g N (wordAt g N rows (k / g)) (2 * (k % g)))
    else if l < Rs.length * g then
      packImpState g N 0 (appendWordS g N rows (appS g N (wordAt g N rows (l / g)) (2 * (l % g))))
    else packImpState g N 2 []) = _
  rw [impStep, impCandidates_ofFn, find?_ofFn_firstIdx (impCandidate Rs) (fun x => p x.1 x.2) t ht]
  by_cases hk : k < Rs.length * g
  · rw [ite_eq_left hk, dite_eq_left hk, hw _ hk]
    rfl
  · have hu (i : ℕ) (hi : i < Rs.length * g) :
        u i = true ↔ q Rs (impCandidate Rs ⟨i, hi⟩).1 (impCandidate Rs ⟨i, hi⟩).2 = true := by
      let c := impCandidate Rs ⟨i, hi⟩
      have ht0 : t i = false := by
        have hn : t i ≠ true := fun hti => hk (firstIdx_lt_iff.2 ⟨i, hi, hti⟩)
        simpa only [Bool.not_eq_true] using hn
      have hp0 : p c.1 c.2 = false := by
        have hn : p c.1 c.2 ≠ true := fun h => Bool.false_ne_true (ht0.symm.trans ((ht i hi).2 h))
        simpa only [Bool.not_eq_true] using hn
      have hcLen : c.1.length < N := Nat.lt_of_succ_lt (hsize i hi)
      have hinside : (chainSub (tensMat C Y) (dirMat C) c.1).map (mulVecRight (dirMat C c.2)) ≤
          LinearMap.range (mulVecRight (tensMat C Y)) := by
        by_contra hh
        have htest := testImproving_iff hB Y (N := c.1.length + 2) (js := c.1) (by omega) c.2
        exact Bool.false_ne_true (hp0.symm.trans (htest.2 hh))
      dsimp only [u, q, rows, s, ys]
      rw [wordAt_impCandidate Rs hRs.le hi, ← letIdx_impCandidate Rs hi,
        ← chainRowsCode_retainedReads N Rs,
        testRetainS_iff O z sys Qi h₁ h₂ C hC Y hRs (fun p hp => by have := hN p hp; omega)
          hnil hcLen c.2 hinside hD,
        testRetain_iff hB Y hnil
          (fun p hp => length_lt_chainSlotCount (List.mem_cons_of_mem _ hp))
          (length_lt_chainSlotCount List.mem_cons_self) c.2 hp0]
    rw [ite_eq_right hk, dite_eq_right hk]
    rw [find?_ofFn_firstIdx (impCandidate Rs) (fun x => q Rs x.1 x.2) u hu]
    by_cases hl : l < Rs.length * g
    · rw [ite_eq_left hl, dite_eq_left hl]
      rw [hw _ hl]
      dsimp only [rows]
      rw [appendWordS_listCode _ (by simpa using hRs)]
      simp [impStateEnc]
      rfl
    · rw [ite_eq_right hl, dite_eq_right hl]
      rfl

end FPNormRank

end Counting
