module

public import SchubertCounting.Paper.CountingLetterRankTabSystems
public import SchubertCounting.Paper.CountingFPNormRound
public import SchubertCounting.Paper.CountingFPRoundTowerField

/-! # Coded cyclic rounding over a tabular working field

Adjoin an extension of the current substitution size, using the
working table as the base. The trials and returned scalar entries are transferred
by the recorded coordinate embedding.
-/

@[expose] public section

namespace Counting.FPNormRank.TabRankShape

open Complexity FPFields FPLinearAlgebra LinearProgramming SkewFields SkewFP Matrix

noncomputable section

variable (Q : TabRankShape)

/-- The substitution size recorded in the second component of a query. -/
abbrev roundHeight (q : List Bool) : ℕ := (pairSnd q).length
/-- The degree of the adjoined extension: the substitution size, and at least one. -/
abbrev roundDegree (q : List Bool) : ℕ := max 1 (roundHeight q)

private theorem roundDegree_unary : UnaryFn roundDegree := (UnaryFn.const 1).max UnaryFn.idx

/-- The extension of the working field by the tower of the round degree. -/
def roundField : FieldCode :=
  towerField rankPrime (Q.workDim ∘ pairFst) roundHeight (Q.workTable ∘ pairFst)
    (UnaryFn.const 2) (fun q => Q.workDim_pos (pairFst q)) (Q.workDim_unary.comp pairFst_mem_FP)
    UnaryFn.idx (mem_FP_comp pairFst_mem_FP Q.workTable_FP)

/-- Canonical arithmetic in the Magnus order over the extended field. -/
def roundOps : CanonOps Q.roundField (Q.g ∘ pairFst) (Q.width ∘ pairFst) :=
  CanonFP.magnusCanonOps _ (Q.g_unary.comp pairFst_mem_FP) (Q.width_unary.comp pairFst_mem_FP)

/-- Embed a working field element in the extended field by appending zero coordinates. -/
def up (q a : List Bool) : List Bool :=
  liftCoords (rankPrime q) (Q.workDim (pairFst q)) (roundDegree q * Q.workDim (pairFst q)) a

/-- Truncate an extended field element to its working field coordinates. -/
def down (q a : List Bool) : List Bool := a.take (Q.workDim (pairFst q) * rankPrime q)

/-- The trial scalar of index `i` of the working field, in the extended field. -/
def roundTrial (q : List Bool) (i : ℕ) : List Bool :=
  Q.up q (trialS (rankPrime q) (Q.workDim (pairFst q)) i)

/-- The basis vectors of the extended field over the working field, in tower coordinates. -/
abbrev roundBasis := towerBasisS rankPrime (Q.workDim ∘ pairFst) roundHeight

/-- The Frobenius of the extended field over the working field, on codes. -/
def roundFrob :=
  towerFrobS rankPrime (Q.workDim ∘ pairFst) roundHeight (Q.workTable ∘ pairFst)
    (UnaryFn.const 2) (fun q => Q.workDim_pos (pairFst q)) (Q.workDim_unary.comp pairFst_mem_FP)
    UnaryFn.idx

/-- The rounding callback at a query, computed over the extended field. -/
def roundAtS (σ : List Bool → List Bool) (q ys : List Bool) (t : ℕ) : List Bool :=
  let z := pairFst q
  normRoundS Q.working Q.roundOps z q (σ z) ys
    (Q.e z) (Q.m z) (Q.n z) (roundDegree q) t (Q.trialBound z + 1)
    (Q.up q) (Q.down q) (Q.roundTrial q) (Q.roundBasis q) (Q.roundFrob q)

/-- The rounding callback for a substitution of size (h) over the working field. -/
def roundS (σ : List Bool → List Bool) (z : List Bool) (h : ℕ) (ys : List Bool) (t : ℕ) :
    List Bool :=
  Q.roundAtS σ (pair z (List.replicate h true)) ys t

private theorem up_FP {Z A : List Bool → List Bool} (hZ : Z ∈ FP) (hA : A ∈ FP) :
    (fun q => Q.up (Z q) (A q)) ∈ FP :=
  liftCoords_FP (UnaryFn.const 2) (Q.workDim_unary.comp (mem_FP_comp hZ pairFst_mem_FP))
    ((roundDegree_unary.mul (Q.workDim_unary.comp pairFst_mem_FP)).comp hZ) hA

private theorem down_FP {Z A : List Bool → List Bool} (hZ : Z ∈ FP) (hA : A ∈ FP) :
    (fun q => Q.down (Z q) (A q)) ∈ FP :=
  take_mem_FP hA ((Q.workDim_unary.mul (UnaryFn.const 2)).comp (mem_FP_comp hZ pairFst_mem_FP))

private theorem roundTrial_FP {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : (fun q => Q.roundTrial (Z q) (I q)) ∈ FP :=
  Q.up_FP hZ
    (trialS_FP (UnaryFn.const 2) (Q.workDim_unary.comp (mem_FP_comp hZ pairFst_mem_FP)) hI)

section Time

attribute [local irreducible] roundField roundOps normRoundS

private theorem roundBasis_FP {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : (fun q => Q.roundBasis (Z q) (I q)) ∈ FP :=
  towerBasisS_FP rankPrime (Q.workDim ∘ pairFst) roundHeight (UnaryFn.const 2)
    (Q.workDim_unary.comp pairFst_mem_FP) UnaryFn.idx hZ hI

private theorem roundFrob_FP {Z A : List Bool → List Bool} (hZ : Z ∈ FP) (hA : A ∈ FP) :
    (fun q => Q.roundFrob (Z q) (A q)) ∈ FP :=
  towerFrobS_FP rankPrime (Q.workDim ∘ pairFst) roundHeight (Q.workTable ∘ pairFst)
    (UnaryFn.const 2) (fun q => Q.workDim_pos (pairFst q)) (Q.workDim_unary.comp pairFst_mem_FP)
    UnaryFn.idx (mem_FP_comp pairFst_mem_FP Q.workTable_FP) hZ hA

private theorem roundAtS_FP {σ Z Y : List Bool → List Bool} {T : List Bool → ℕ}
    (hσ : σ ∈ FP) (hZ : Z ∈ FP) (hY : Y ∈ FP) (hT : UnaryFn T) :
    (fun q => Q.roundAtS σ (Z q) (Y q) (T q)) ∈ FP := by
  unfold roundAtS
  let A := fun q => pairFst (Z q)
  have hA : A ∈ FP := mem_FP_comp hZ pairFst_mem_FP
  exact normRoundS_FP (B := Q.working) (F := Q.roundField) Q.roundOps
    (Q.g_unary.comp pairFst_mem_FP) (Q.width_unary.comp pairFst_mem_FP)
    (Z₀ := A) (Z := Z) (X := σ ∘ A) (Y := Y)
    (E := Q.e ∘ A) (M := Q.m ∘ A) (N := Q.n ∘ A)
    (H := roundDegree ∘ Z) (Goal := T) (T := fun q => Q.trialBound (A q) + 1)
    (Up := Q.up ∘ Z) (Down := Q.down ∘ Z) (Trial := Q.roundTrial ∘ Z)
    (Basis := Q.roundBasis ∘ Z) (Frob := Q.roundFrob ∘ Z)
    hA hZ (mem_FP_comp hA hσ) hY (Q.e_unary.comp hA) (Q.m_unary.comp hA) (Q.n_unary.comp hA)
    (roundDegree_unary.comp hZ) hT ((Q.trialBound_unary.add (UnaryFn.const 1)).comp hA)
    (fun hC hS => Q.up_FP (mem_FP_comp hC hZ) hS)
    (fun hC hS => Q.down_FP (mem_FP_comp hC hZ) hS)
    (fun hC hI => Q.roundTrial_FP (mem_FP_comp hC hZ) hI)
    (fun hC hI => Q.roundBasis_FP (mem_FP_comp hC hZ) hI)
    (fun hC hS => Q.roundFrob_FP (mem_FP_comp hC hZ) hS)

end Time

/-- The tabular rounding callback is polynomial-time. -/
theorem roundS_FP {σ Z Y : List Bool → List Bool} {H T : List Bool → ℕ}
    (hσ : σ ∈ FP) (hZ : Z ∈ FP) (hY : Y ∈ FP) (hH : UnaryFn H) (hT : UnaryFn T) :
    (fun q => Q.roundS σ (Z q) (H q) (Y q) (T q)) ∈ FP :=
  Q.roundAtS_FP hσ (mem_FP_pair hZ (hH.replicate_mem_FP true)) hY hT

private theorem roundAt_spec (σ : List Bool → List Bool) (q : List Bool)
    (hv : ValidTab (rankPrime q) (Q.baseDim (pairFst q)) (Q.baseTable (pairFst q)))
    {h t : ℕ} (hq : roundDegree q = h + 1)
    (sys : Fin (Q.e (pairFst q)) →
      LinSystem (Q.working.K (pairFst q)) (Fin (Q.g (pairFst q)))
        (Fin (Q.m (pairFst q))) (Fin (Q.n (pairFst q))) (Fin (Q.n (pairFst q))))
    (Qi : Fin (Q.e (pairFst q)) → Matrix (Fin (Q.m (pairFst q))) (Fin (Q.m (pairFst q)))
      (SeriesField (Q.working.K (pairFst q)) (Fin (Q.g (pairFst q))) 0))
    (hCode : σ (pairFst q) = sysListCode Q.working (pairFst q) (Q.g (pairFst q))
      (Q.m (pairFst q)) (Q.n (pairFst q)) sys)
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin (Q.e (pairFst q)) → Matrix (Fin (Q.n (pairFst q))) (Fin (Q.n (pairFst q)))
      (SkewD (Q.working.K (pairFst q)) (Q.g (pairFst q))))
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    (Y : Fin (Q.e (pairFst q)) → Matrix (Fin (h + 1)) (Fin (h + 1)) (Q.working.K (pairFst q)))
    (hBound : h + 1 ≤ algoQueryCap (Q.n (pairFst q)))
    (hT : Q.n (pairFst q) * (h + 1) < Q.trialBound (pairFst q) + 1)
    (hY : (t - 1) * (h + 1) < rightRank (tensMat C Y)) :
    ∃ Y', Q.roundAtS σ q (subCode Q.working (pairFst q) (Q.e (pairFst q)) (h + 1) Y) t =
      subCode Q.working (pairFst q) (Q.e (pairFst q)) (h + 1) Y' ∧
      HasBlocks (tensMat C Y') t := by
  have hvW := Q.workTable_valid (pairFst q) hv
  obtain ⟨alg, τ, b, hτ, hb, hf, hUp, hDown⟩ :=
    towerCodedModel rankPrime (Q.workDim ∘ pairFst) roundHeight (Q.workTable ∘ pairFst)
      (UnaryFn.const 2) (fun q => Q.workDim_pos (pairFst q)) (Q.workDim_unary.comp pairFst_mem_FP)
      UnaryFn.idx (mem_FP_comp pairFst_mem_FP Q.workTable_FP) q hvW hq
  let _ : Algebra (Q.working.K (pairFst q)) (Q.roundField.K q) := alg
  let a := Q.trial (pairFst q) hv
  have ha : Set.InjOn a (Set.Iio (Q.trialBound (pairFst q) + 1)) := fun _ hi _ hj h =>
    Q.trial_inj _ hv (Nat.le_of_lt_succ (Set.mem_Iio.mp hi))
        (Nat.le_of_lt_succ (Set.mem_Iio.mp hj)) h
  have ht (i : ℕ) : Q.roundTrial q i = Q.roundField.enc q
      (algebraMap (Q.working.K (pairFst q)) (Q.roundField.K q) (a i)) := by
    unfold roundTrial
    rw [Q.trial_enc (pairFst q) hv]
    exact hUp _
  have hD (k : ℕ) (hk : k ≤ Q.n (pairFst q)) :
      widthD (Q.g (pairFst q)) (Q.e (pairFst q) * (Q.m (pairFst q) * (h + 1)) + k * (h + 1)) ≤
        Q.width (pairFst q) := by
    apply le_trans _ (Q.rankWidth_le (pairFst q) hBound)
    unfold widthD width₀
    gcongr
  unfold roundAtS
  dsimp only
  rw [hq, hCode]
  exact normRoundS_spec (B := Q.working) Q.roundOps (pairFst q) q sys Qi h₁ h₂ C hC τ b hτ
    a ha (Q.up q) (Q.down q) (Q.roundTrial q) (Q.roundBasis q) (Q.roundFrob q)
    hUp hDown ht hb hf hD hT Y hY

/-- The callback supplies the required full whole-block square on every legal rank loop call. -/
theorem roundS_spec (σ : List Bool → List Bool) (z : List Bool)
    (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z))
    (sys : Fin (Q.e z) → LinSystem (Q.working.K z) (Fin (Q.g z))
      (Fin (Q.m z)) (Fin (Q.n z)) (Fin (Q.n z)))
    (Qi : Fin (Q.e z) → Matrix (Fin (Q.m z)) (Fin (Q.m z))
      (SeriesField (Q.working.K z) (Fin (Q.g z)) 0))
    (hCode : σ z = sysListCode Q.working z (Q.g z) (Q.m z) (Q.n z) sys)
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin (Q.e z) → Matrix (Fin (Q.n z)) (Fin (Q.n z)) (SkewD (Q.working.K z) (Q.g z)))
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    {h : ℕ} (Y : Fin (Q.e z) → Matrix (Fin h) (Fin h) (Q.working.K z)) (t : ℕ)
    (hBound : h ≤ algoQueryCap (Q.n z)) (hh : 0 < h)
    (hT : Q.n z * h < Q.trialBound z + 1) (hY : (t - 1) * h < rightRank (tensMat C Y)) :
    ∃ Y', Q.roundS σ z h (subCode Q.working z (Q.e z) h Y) t =
      subCode Q.working z (Q.e z) h Y' ∧ HasBlocks (tensMat C Y') t := by
  cases h with
  | zero => omega
  | succ h =>
    unfold roundS
    generalize he : pair z (List.replicate (h + 1) true) = q
    have hz : pairFst q = z := by rw [← he, pairFst_pair]
    have hq : roundDegree q = h + 1 := by
      rw [← he, roundDegree, roundHeight, pairSnd_pair, List.length_replicate,
        max_eq_right (by omega)]
    clear he
    subst z
    exact Q.roundAt_spec σ q hv hq sys Qi hCode h₁ h₂ C hC Y hBound hT hY

end

end Counting.FPNormRank.TabRankShape
