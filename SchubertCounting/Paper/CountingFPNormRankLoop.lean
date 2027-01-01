module

public import SchubertCounting.Paper.CountingFPNormRankStepSpec

/-!
# The rank loop on codes

From the size-one zero substitution, run the fixed-width step at most one more time
than the matrix size. Read the resulting whole-block rank by one last rank query.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra Complexity LinearProgramming SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- The final coded substitution of the rank algorithm. -/
def normRankAlgoS (O : CanonOps F G D) (z ss ts : List Bool) (R : ℕ → List Bool → ℕ → List Bool)
    (e m n r : ℕ) : List Bool :=
  let U := algoCapacity n
  loopN (fun _ => normRankStepS O z ss ts R e m n U r) (n + 1)
    (packSubS F z e U 1 (zeroSubS F z e 1))

/-- The whole-block rank returned by the coded rank algorithm. -/
def normRankAlgoTS (O : CanonOps F G D) (z ss ts : List Bool) (R : ℕ → List Bool → ℕ → List Bool)
    (e m n r : ℕ) : ℕ :=
  let out := normRankAlgoS O z ss ts R e m n r
  let h := subSizeS out
  normRankS O z ss e m n h (subDataS F z e (algoCapacity n) h out) / h

/-- The full rank loop on codes is polynomial-time. -/
theorem normRankAlgoS_FP (O : CanonOps F G D) (hG : UnaryFn G) (hD : UnaryFn D)
    {R : List Bool → ℕ → List Bool → ℕ → List Bool} (hR : NormRoundFP R)
    {X Z Ss Ts : List Bool → List Bool} {E M N T : List Bool → ℕ}
    (hX : X ∈ FP) (hZ : Z ∈ FP) (hSs : Ss ∈ FP) (hTs : Ts ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hT : UnaryFn T) :
    (fun q => normRankAlgoS O (Z q) (Ss q) (Ts q) (R (X q)) (E q) (M q) (N q) (T q)) ∈ FP := by
  have hU := algoCapacity_unary hN
  have h1 := UnaryFn.const 1
  have hstart := packSubS_FP (F := F) hZ (zeroSubS_FP F hZ hE h1) hE hU h1
  exact loopN_mem_FP
    (step := fun q _ => normRankStepS O (Z q) (Ss q) (Ts q) (R (X q)) (E q) (M q) (N q)
      (algoCapacity (N q)) (T q))
    (normRankStepS_FP O hG hD hR (mem_FP_comp ctx₂_mem_FP hX) (mem_FP_comp ctx₂_mem_FP hZ)
      (mem_FP_comp ctx₂_mem_FP hSs) (mem_FP_comp ctx₂_mem_FP hTs)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) (hE.comp ctx₂_mem_FP) (hM.comp ctx₂_mem_FP)
      (hN.comp ctx₂_mem_FP) (hU.comp ctx₂_mem_FP) (hT.comp ctx₂_mem_FP)) hstart (hN.add h1)
    (stateLen_unary (F := F) hZ hE hU)
    (fun q _ s hs => length_normRankStepS O (Z q) (Ss q) (Ts q) (R (X q)) (E q) (M q) (N q)
      (algoCapacity (N q)) (T q) s hs)
    (fun _ => length_packSubS _ _ _ _ _ _)

/-- Computing the final whole-block rank is polynomial-time. -/
theorem normRankAlgoTS_unary (O : CanonOps F G D) (hG : UnaryFn G) (hD : UnaryFn D)
    {R : List Bool → ℕ → List Bool → ℕ → List Bool} (hR : NormRoundFP R)
    {X Z Ss Ts : List Bool → List Bool} {E M N T : List Bool → ℕ}
    (hX : X ∈ FP) (hZ : Z ∈ FP) (hSs : Ss ∈ FP) (hTs : Ts ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hT : UnaryFn T) :
    UnaryFn fun q => normRankAlgoTS O (Z q) (Ss q) (Ts q) (R (X q)) (E q) (M q) (N q) (T q) := by
  have hS := normRankAlgoS_FP O hG hD hR hX hZ hSs hTs hE hM hN hT
  have hh := subSizeS_unary hS
  have hys := subDataS_FP (F := F) hZ hS hE (algoCapacity_unary hN) hh
  exact (normRankS_unary O hG hD hZ hSs hys hE hM hN hh).div hh

private theorem loopN_normRankStep_eq_run {K I : Type*} [Field K] [DecidableEq I]
    (A : NormRankOps K I) (f : ℕ) (s : SizedSubst K I) :
    loopN (fun _ q => (normRankStep A q).getD q) f s = normRankRun A f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    rw [loopN_roundCorner_succ, normRankRun]
    cases hs : normRankStep A s with
    | none =>
      simp only [Option.getD_none]
      have hfixed (k : ℕ) : loopN (fun _ q => (normRankStep A q).getD q) k s = s := by
        induction k with
        | zero => rfl
        | succ k ih' => rw [loopN_succ, ih', hs, Option.getD_none]
      exact hfixed f
    | some s' =>
      simp only [Option.getD_some]
      exact ih s'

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
  (hBnd : normRankTrialBound n < r)

include h₁ h₂ hC hB hts hR hD hBnd in
/-- The coded loop returns the substitution of the mathematical rank algorithm. -/
theorem normRankAlgoS_eq :
    let A := withImpNormRank n B (impDirections e)
    let out := normRankAlgo A n
    normRankAlgoS O z (sysListCode F z (G z) m n sys) (trialsCode F z ts) R e m n r =
      packSubS F z e (algoCapacity n) out.1 (subCode F z e out.1 out.2) := by
  let A := withImpNormRank n B (impDirections e)
  let start : SizedSubst (F.K z) (Fin e) := ⟨1, fun _ => 0⟩
  let adv := fun q : SizedSubst (F.K z) (Fin e) => (normRankStep A q).getD q
  let enc := fun q : SizedSubst (F.K z) (Fin e) =>
    packSubS F z e (algoCapacity n) q.1 (subCode F z e q.1 q.2)
  let step := normRankStepS O z (sysListCode F z (G z) m n sys) (trialsCode F z ts) R e m n
    (algoCapacity n) r
  have hA : A.Spec C := withImpNormRank_spec hB fun _ d => mem_impDirections d
  have hT : A.trials = List.ofFn ts := hts
  have hB' : normRankTrialBound n < A.trials.length := by rwa [hT, List.length_ofFn]
  have hInv (k : ℕ) : let s := loopN (fun _ => adv) k start;
      0 < s.1 ∧ s.1 ≤ normRankFloor A s + 1 := by
    apply loopN_induction (fun _ => adv) (fun s => 0 < s.1 ∧ s.1 ≤ normRankFloor A s + 1)
      start k ⟨one_pos, Nat.le_add_left _ _⟩
    rintro i hi ⟨h, Y⟩ ⟨hh, hY⟩
    dsimp only [adv]
    cases hs : normRankStep A ⟨h, Y⟩ with
    | none => simpa only [hs, Option.getD_none] using And.intro hh hY
    | some s' =>
      obtain ⟨hp, hc, _⟩ := normRankStep_some hA hB' Y hh hY hs
      simpa only [hs, Option.getD_some] using And.intro hp hc
  have hloop := loopN_semiconj enc (fun _ => step) (fun _ => adv) start (n + 1) (by
    intro i _
    obtain ⟨hh, hcur⟩ := hInv i
    exact normRankStepS_eq O z sys Qi h₁ h₂ C hC hB ts hts hR hD _ hh hcur hBnd)
  rw [normRankAlgoS]
  dsimp only
  rw [zeroSubS_eq]
  change loopN (fun _ => step) (n + 1) (enc start) = enc (normRankAlgo A n)
  rw [hloop]
  exact congrArg enc (loopN_normRankStep_eq_run A (n + 1) start)

include h₁ h₂ hC hB hts hR hD hBnd in
/-- The coded rank algorithm computes the maximum normalized rank. -/
theorem normRankAlgoTS_eq :
    normRankAlgoTS O z (sysListCode F z (G z) m n sys) (trialsCode F z ts) R e m n r =
      normRankAlgoValue (withImpNormRank n B (impDirections e)) n := by
  let A := withImpNormRank n B (impDirections e)
  let out := normRankAlgo A n
  have hA : A.Spec C := withImpNormRank_spec hB fun _ d => mem_impDirections d
  have hT : A.trials = List.ofFn ts := hts
  have hB' : normRankTrialBound n < A.trials.length := by rwa [hT, List.length_ofFn]
  obtain ⟨_, hh, _, _⟩ := normRankAlgo_spec hA hB'
  change out.1 ≤ normRankAlgoValue A n + 1 at hh
  have ht : normRankAlgoValue A n ≤ n := normRankFloor_le hA out
  have hU : out.1 ≤ algoCapacity n := (show out.1 ≤ n + 1 by omega).trans (le_algoCapacity n)
  rw [normRankAlgoTS]
  dsimp only
  rw [normRankAlgoS_eq O z sys Qi h₁ h₂ C hC hB ts hts hR hD hBnd]
  change normRankS O z _ e m n (subSizeS (packSubS F z e (algoCapacity n) out.1 _))
    (subDataS F z e (algoCapacity n) (subSizeS (packSubS F z e (algoCapacity n) out.1 _))
      (packSubS F z e (algoCapacity n) out.1 (subCode F z e out.1 out.2))) /
      subSizeS (packSubS F z e (algoCapacity n) out.1 (subCode F z e out.1 out.2)) = _
  rw [subSizeS_pack F z e _ _ _ hU, subDataS_pack F z hU out.2,
    normRankS_eq O z sys Qi h₁ h₂ C hC out.2 (hD _ (hU.trans (le_max_left _ _))),
    ← hA.rk_eq out.1 out.2]
  rfl

end FPNormRank

end Counting

