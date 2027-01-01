module

public import SchubertCounting.Paper.CountingLetterRankTabRound
public import SchubertCounting.Paper.CountingFPNormRankCertified

/-! # Polynomial-time tabular rank run

The existing coded rank loop uses the working-field systems and cyclic rounding.
Its terminal state gives both the normalized untreated rank and a substitution
attaining that rank.
-/

@[expose] public section

namespace Counting.FPNormRank.TabRankShape

open Complexity FPFields FPLinearAlgebra LinearProgramming SkewFields SkewFP Matrix

noncomputable section

variable (Q : TabRankShape) (σ : List Bool → List Bool)

/-- The represented coefficient systems lifted to the working field. -/
def workSystemsS (z : List Bool) : List Bool := Q.liftSystemsS (σ z) z

/-- The final packed substitution of the rank loop. -/
def rankStateS (z : List Bool) : List Bool :=
  normRankAlgoS Q.ops z (Q.workSystemsS σ z) (Q.trialsS z) (Q.roundS (Q.workSystemsS σ) z)
    (Q.e z) (Q.m z) (Q.n z) (Q.trialBound z + 1)

/-- The normalized rank of the last-group pencil. -/
def rankS (z : List Bool) : ℕ :=
  normRankAlgoTS Q.ops z (Q.workSystemsS σ z) (Q.trialsS z) (Q.roundS (Q.workSystemsS σ) z)
    (Q.e z) (Q.m z) (Q.n z) (Q.trialBound z + 1)

/-- Computing the normalized rank is polynomial-time in unary. -/
theorem rankS_unary (hσ : σ ∈ FP) : UnaryFn (Q.rankS σ) := by
  have hSS : Q.workSystemsS σ ∈ FP := Q.liftSystemsS_FP hσ
  have hR : NormRoundFP (Q.roundS (Q.workSystemsS σ)) :=
    fun hZ hY hH hT => Q.roundS_FP hSS hZ hY hH hT
  exact normRankAlgoTS_unary Q.ops Q.g_unary Q.width_unary hR id_mem_FP id_mem_FP hSS Q.trialsS_FP
    Q.e_unary Q.m_unary Q.n_unary (Q.trialBound_unary.add (UnaryFn.const 1))

/-- The rank run uses any working-field model whose coefficient map has the coded padding. -/
theorem rankRun_spec_of_padding (z : List Bool)
    (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z))
    [Algebra (Q.base.K z) (Q.working.K z)]
    (hPad : ∀ a, liftCoords (rankPrime z) (Q.baseDim z) (Q.workDim z) (Q.base.enc z a) =
      Q.working.enc z (algebraMap (Q.base.K z) (Q.working.K z) a))
    (C : Fin (Q.e z) → Matrix (Fin (Q.n z)) (Fin (Q.n z)) (SkewD (Q.base.K z) (Q.g z)))
    (sys : Fin (Q.e z) → LinSystem (Q.base.K z) (Fin (Q.g z)) (Fin (Q.m z))
      (Fin (Q.n z)) (Fin (Q.n z)))
    (Qi : Fin (Q.e z) → Matrix (Fin (Q.m z)) (Fin (Q.m z))
      (SeriesField (Q.base.K z) (Fin (Q.g z)) 0))
    (hCode : σ z = sysListCode Q.base z (Q.g z) (Q.m z) (Q.n z) sys)
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0) :
    ∃ (h : ℕ) (Y : Fin (Q.e z) → Matrix (Fin h) (Fin h) (Q.working.K z)),
      Q.rankStateS σ z =
        packSubS Q.working z (Q.e z) (algoCapacity (Q.n z)) h
          (subCode Q.working z (Q.e z) h Y) ∧
      0 < h ∧ h ≤ Q.rankS σ z + 1 ∧ rightRank (secondMat (Q.working.K z) C Y) = Q.rankS σ z * h ∧
      ∃ L, SecondRankAt C (Q.rankS σ z) L := by
  let K := Q.working.K z
  let _ : Finite K := by
    change Finite (GaloisField (rankPrime z) (robDeg rankPrime Q.workDim Q.workTable z))
    infer_instance
  let _ : Fintype K := Fintype.ofFinite K
  let _ : FiniteDimensional (Q.base.K z) K := Module.Finite.of_finite
  let W := extC K C
  let f := algebraMap (Q.base.K z) K
  let S := fun i => OptFP.mapLin f (sys i)
  let P := fun i => (Qi i).map (extendConst (K := K) 0)
  have hValue (i) := OptFP.mapLin_value (K := K) (sys i) 0 (Qi i) (h₁ i) (h₂ i)
  have hL : ∀ i, (S i).square 0 * P i = 1 := fun i => (hValue i).1
  have hR : ∀ i, P i * (S i).square 0 = 1 := fun i => (hValue i).2.1
  have hW : ∀ i, (W i).map (skewInc _ _) = (S i).outMat 0 * P i * (S i).inMat 0 := by
    intro i
    rw [(hValue i).2.2, ← hC i]
    rfl
  have hS : Q.workSystemsS σ z = sysListCode Q.working z (Q.g z) (Q.m z) (Q.n z) S := by
    unfold workSystemsS
    rw [hCode, Q.liftSystemsS_eq z f hPad]
  let ts := fun i : Fin (Q.trialBound z + 1) => Q.trial z hv i
  have hts : Function.Injective ts := fun i j hij =>
    Fin.ext (Q.trial_inj z hv (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)
  let R := Q.roundS (Q.workSystemsS σ) z
  have hr h Y t (hc : h ≤ algoCapacity (Q.n z)) (hh : 0 < h)
      (hsmall : Q.n z * h < Q.trialBound z + 1) (hRank : (t - 1) * h < rightRank (tensMat W Y)) :
      ∃ Y', R h (subCode Q.working z (Q.e z) h Y) t = subCode Q.working z (Q.e z) h Y' ∧
        HasBlocks (tensMat W Y') t :=
    Q.roundS_spec (Q.workSystemsS σ) z hv S P hS hL hR W hW Y t
      (hc.trans (le_max_left _ _)) hh hsmall hRank
  have hB : normRankTrialBound (Q.n z) < Q.trialBound z + 1 :=
    (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  obtain ⟨h, Y, hState, hh, hCap, hRank, L, hL'⟩ := normRankAlgoTS_spec Q.ops z C S P hL hR hW
    ts hts hB R hr (fun _ hh => Q.rankWidth_le z hh)
  refine ⟨h, Y, ?_, hh, ?_, ?_, L, ?_⟩
  · simpa only [rankStateS, hS, Q.trialsS_eq z hv] using hState
  · simpa only [rankS, hS, Q.trialsS_eq z hv] using hCap
  · simpa only [rankS, hS, Q.trialsS_eq z hv] using hRank
  · simpa only [rankS, hS, Q.trialsS_eq z hv] using hL'

/-- A valid code of full coefficient systems gives the exact rank and an attaining tuple. -/
theorem rankRun_spec (z : List Bool)
    (hv : ValidTab (rankPrime z) (Q.baseDim z) (Q.baseTable z))
    (C : Fin (Q.e z) → Matrix (Fin (Q.n z)) (Fin (Q.n z)) (SkewD (Q.base.K z) (Q.g z)))
    (sys : Fin (Q.e z) → LinSystem (Q.base.K z) (Fin (Q.g z)) (Fin (Q.m z))
      (Fin (Q.n z)) (Fin (Q.n z)))
    (Qi : Fin (Q.e z) → Matrix (Fin (Q.m z)) (Fin (Q.m z))
      (SeriesField (Q.base.K z) (Fin (Q.g z)) 0))
    (hCode : σ z = sysListCode Q.base z (Q.g z) (Q.m z) (Q.n z) sys)
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0) :
    ∃ alg : Algebra (Q.base.K z) (Q.working.K z),
      letI := alg
      ∃ (h : ℕ) (Y : Fin (Q.e z) → Matrix (Fin h) (Fin h) (Q.working.K z)),
        Q.rankStateS σ z =
          packSubS Q.working z (Q.e z) (algoCapacity (Q.n z)) h
            (subCode Q.working z (Q.e z) h Y) ∧
        0 < h ∧ h ≤ Q.rankS σ z + 1 ∧ rightRank (secondMat (Q.working.K z) C Y) = Q.rankS σ z * h ∧
        ∃ L, SecondRankAt C (Q.rankS σ z) L := by
  obtain ⟨alg, _, hPad⟩ := Q.working_model z hv
  let _ := alg
  exact ⟨alg, Q.rankRun_spec_of_padding σ z hv hPad C sys Qi hCode h₁ h₂ hC⟩

end

end Counting.FPNormRank.TabRankShape
