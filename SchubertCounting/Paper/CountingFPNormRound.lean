module

public import SchubertCounting.Paper.CountingFPRoundBridge
public import SchubertCounting.Paper.CountingFPRoundSpec

/-!
# The coded rounding subroutine of the normalized-rank algorithm

The code produced by the tower algorithm descends to the working field, with an invertible
square of the requested size.
-/

@[expose] public section

namespace Counting.FPNormRank

open FPLinearAlgebra SkewFields SkewFP Matrix

/-- The rounding callback returns the code of a rounding of the input over the working field. -/
theorem normRoundS_spec {B F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
    (z₀ z : List Bool) [Algebra (B.K z₀) (F.K z)] {e m n h t T : ℕ}
    (sys : Fin e → LinSystem (B.K z₀) (Fin (G z)) (Fin m) (Fin n) (Fin n))
    (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (B.K z₀) (Fin (G z)) 0))
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (B.K z₀) (G z)))
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    (σ : F.K z ≃ₐ[B.K z₀] F.K z) (b : Module.Basis (Fin (h + 1)) (B.K z₀) (F.K z))
    (hσ : orderOf σ = h + 1) (a : ℕ → B.K z₀) (ha : Set.InjOn a (Set.Iio T))
    (up down : List Bool → List Bool) (trial basis : ℕ → List Bool)
    (frob : List Bool → List Bool)
    (hUp : ∀ x, up (B.enc z₀ x) = F.enc z (algebraMap (B.K z₀) (F.K z) x))
    (hDown : ∀ x, down (F.enc z (algebraMap (B.K z₀) (F.K z) x)) = B.enc z₀ x)
    (hTrial : ∀ i, trial i = F.enc z (algebraMap (B.K z₀) (F.K z) (a i)))
    (hBasis : ∀ j : Fin (h + 1), basis j = F.enc z (b j))
    (hFrob : ∀ x, frob (F.enc z x) = F.enc z (σ x))
    (hD : ∀ k ≤ n, widthD (G z) (e * (m * (h + 1)) + k * (h + 1)) ≤ D z)
    (hT : n * (h + 1) < T) (Y : Fin e → Matrix (Fin (h + 1)) (Fin (h + 1)) (B.K z₀))
    (hY : (t - 1) * (h + 1) < rightRank (tensMat C Y)) :
    ∃ Y' : Fin e → Matrix (Fin (h + 1)) (Fin (h + 1)) (B.K z₀),
      normRoundS B O z₀ z (sysListCode B z₀ (G z) m n sys) (subCode B z₀ e (h + 1) Y)
          e m n (h + 1) t T up down trial basis frob = subCode B z₀ e (h + 1) Y' ∧
      HasBlocks (tensMat C Y') t := by
  let φ := algebraMap (B.K z₀) (F.K z)
  let S := fun f => OptFP.mapLin φ (sys f)
  let Q := fun f => (Qi f).map (extendConst (K := F.K z) 0)
  have hModel (f : Fin e) := OptFP.mapLin_value (K := F.K z) (sys f) 0 (Qi f) (h₁ f) (h₂ f)
  have hCT (f : Fin e) :
      (extC (F.K z) C f).map (skewInc _ _) = (S f).outMat 0 * Q f * (S f).inMat 0 := by
    rw [(hModel f).2.2, ← hC f]
    rfl
  obtain ⟨Y', hY', hB⟩ := roundTowerS_spec O z S Q
    (fun f => (hModel f).1) (fun f => (hModel f).2.1) C hCT σ b hσ a ha trial basis frob
    hTrial hBasis hFrob hD hT Y hY
  refine ⟨Y', ?_, hB⟩
  unfold normRoundS
  rw [roundMapCodes_sysListCode B F z₀ z φ sys up hUp,
    roundMapCodes_subCode_up B F z₀ z φ Y up hUp]
  change roundMapCodes (F.w z) (e * ((h + 1) * (h + 1))) down
    (roundTowerS O z (sysListCode F z (G z) m n S)
      (subCode F z e (h + 1) fun f => (Y f).map (algebraMap (B.K z₀) (F.K z)))
      e m n (h + 1) t T trial basis frob) = _
  rw [hY', roundMapCodes_subCode_down B F z₀ z φ Y' down hDown]

end Counting.FPNormRank
