module

public import SchubertCounting.Paper.CountingFPNormRankLoop
public import SchubertCounting.Paper.CountingFPNormRankBind

/-!
# The certified normalized rank of the coded substitution

When the system outputs extend the given matrices to the working field, the coded
rank is the maximum normalized rank `max_{h,K,Y} rank M(Y) / h`.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix FPLinearAlgebra LinearProgramming SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D) (z : List Bool)
  {e m n r : ℕ} {k : Type} [Field k] [Fintype (F.K z)] [Algebra k (F.K z)]
  [FiniteDimensional k (F.K z)] [IsGalois k (F.K z)]
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD k (G z)))
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (hC : ∀ f, (extC (F.K z) C f).map (skewInc _ _) =
    (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  (ts : Fin r → F.K z) (hTs : Function.Injective ts) (hTrial : normRankTrialBound n < r)
  (R : ℕ → List Bool → ℕ → List Bool)
  (hR : ∀ (h : ℕ) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) (t : ℕ), h ≤ algoCapacity n →
    0 < h → n * h < r → (t - 1) * h < rightRank (tensMat (extC (F.K z) C) Y) →
    ∃ Y', R h (subCode F z e h Y) t = subCode F z e h Y' ∧
      HasBlocks (tensMat (extC (F.K z) C) Y') t)
  (hD : ∀ h ≤ algoQueryCap n, widthD (G z) (e * (m * h) + n * h) ≤ D z)

include h₁ h₂ hC hTs hTrial hR hD in
/-- **The coded rank is the maximum normalized rank.** The recorded substitution attains the maximum
normalized rank, which also gives the defect of the smallest maximizing subspace. -/
theorem normRankAlgoTS_spec :
    let ss := sysListCode F z (G z) m n sys
    let trials := trialsCode F z ts
    let t := normRankAlgoTS O z ss trials R e m n r
    ∃ (h : ℕ) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)),
      normRankAlgoS O z ss trials R e m n r =
        packSubS F z e (algoCapacity n) h (subCode F z e h Y) ∧
      0 < h ∧ h ≤ t + 1 ∧ rightRank (secondMat (F.K z) C Y) = t * h ∧
      ∃ L, SecondRankAt C t L := by
  let B := withNormRoundCode F z (extC (F.K z) C) ts R
  let A := withImpNormRank n B (impDirections e)
  have hB : B.Spec (extC (F.K z) C) := withNormRoundCode_spec F z _ ts R hTs
  have hA : A.Spec (extC (F.K z) C) := withImpNormRank_spec hB fun _ d => mem_impDirections d
  have hRel : NormRoundRel F z (U := algoCapacity n) (extC (F.K z) C) B R :=
    withNormRoundCode_rel F z _ ts R hR
  have hts : B.trials = List.ofFn ts := rfl
  have ht' : A.trials = List.ofFn ts := hts
  have hBnd : normRankTrialBound n < A.trials.length := by rwa [ht', List.length_ofFn]
  obtain ⟨hh, hcap, hRank, hL⟩ := normRankAlgo_secondRankAt C A hA hBnd
  have hy := normRankAlgoS_eq O z sys Qi h₁ h₂ (extC (F.K z) C) hC hB ts hts hRel hD hTrial
  have ht := normRankAlgoTS_eq O z sys Qi h₁ h₂ (extC (F.K z) C) hC hB ts hts hRel hD hTrial
  dsimp only at hy ⊢
  rw [ht]
  exact ⟨(normRankAlgo A n).1, (normRankAlgo A n).2, hy, hh, hcap, hRank, hL⟩

end FPNormRank

end Counting

