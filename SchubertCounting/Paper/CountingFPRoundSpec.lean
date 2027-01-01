module

public import SchubertCounting.Paper.CountingFPRoundStages

/-!
# Correctness of rounding in the coded tower

After the cyclic coefficient replacements, the affine block pencil lies in the cyclic
division ring. Growing the square, specializing it, and replacing its ordinary entries
gives a full-rank square defined over the base field.
-/

@[expose] public section

namespace Counting.FPNormRank

open FPLinearAlgebra SkewFields SkewFP Matrix LinearProgramming

/-- The coded rounding algorithm returns a base-field substitution with the required square. -/
theorem roundTowerS_spec {K : Type*} [Field K] {F : FieldCode} {G D : List Bool → ℕ}
    (O : CanonOps F G D) (z : List Bool) [Algebra K (F.K z)] {e m n h t T : ℕ}
    (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
    (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD K (G z)))
    (hC : ∀ f, (extC (F.K z) C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    (σ : F.K z ≃ₐ[K] F.K z) (b : Module.Basis (Fin (h + 1)) K (F.K z))
    (hσ : orderOf σ = h + 1) (a : ℕ → K) (ha : Set.InjOn a (Set.Iio T))
    (trial basis : ℕ → List Bool) (frob : List Bool → List Bool)
    (hTrial : ∀ i, trial i = F.enc z (algebraMap K (F.K z) (a i)))
    (hBasis : ∀ j : Fin (h + 1), basis j = F.enc z (b j))
    (hFrob : ∀ x, frob (F.enc z x) = F.enc z (σ x))
    (hD : ∀ k ≤ n, widthD (G z) (e * (m * (h + 1)) + k * (h + 1)) ≤ D z)
    (hT : n * (h + 1) < T) (Y : Fin e → Matrix (Fin (h + 1)) (Fin (h + 1)) K)
    (hY : (t - 1) * (h + 1) < rightRank (tensMat C Y)) :
    ∃ Y' : Fin e → Matrix (Fin (h + 1)) (Fin (h + 1)) K,
      roundTowerS O z (sysListCode F z (G z) m n sys)
          (subCode F z e (h + 1) fun f => (Y f).map (algebraMap K (F.K z)))
          e m n (h + 1) t T trial basis frob =
        subCode F z e (h + 1) (fun f => (Y' f).map (algebraMap K (F.K z))) ∧
      HasBlocks (tensMat C Y') t := by
  let H := h + 1
  let sc := sysListCode F z (G z) m n sys
  let gal := F.matEnc z (roundGalAt σ b) H H
  let CT := extC (F.K z) C
  let YT := fun f => (Y f).map (algebraMap K (F.K z))
  let A := fun i => algebraMap K (F.K z) (a i)
  have ha' : Set.InjOn A (Set.Iio T) := fun i hi j hj he =>
    ha hi hj ((algebraMap K (F.K z)).injective he)
  have hSize : (t - 1) * H + 1 ≤ n * H := by
    have hCard : rightRank (tensMat C Y) ≤ n * H := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using (rightRank_le_card (tensMat C Y))
    exact (Nat.succ_le_of_lt hY).trans hCard
  have ht : t ≤ n := by
    have h := Nat.lt_of_mul_lt_mul_right
      (show (t - 1) * H < n * H from lt_of_lt_of_le (Nat.lt_succ_self _) hSize)
    omega
  have hRankT : (t - 1) * H + 1 ≤ rightRank (tensMat CT YT) := by
    rw [show tensMat CT YT = _ from tensMat_extC C Y, rightRank_map_ringHom]
    exact Nat.succ_le_of_lt hY
  obtain ⟨β, hβ, hβRank⟩ := roundCoeffsS_spec O z sys Qi h₁ h₂ CT hC σ b hσ a ha trial hTrial
    YT (hD n le_rfl) (hSize.trans_lt hT) hRankT
  let βL := fun i => algebraMap K (F.K z) (β i)
  let x := F.vecEnc z βL (e * (H * H))
  let c := fun (f : Fin e) (j : Fin H) =>
    ∑ l : Fin H, algebraMap K (F.K z) (β (roundSlot H f j l)) * b l
  let P₀ := tensMat CT fun f => cycVlow σ (c f)
  let P₁ := tensMat CT fun f => cycVup σ (c f)
  have hCyc (α : F.K z) : tensMat CT (roundCycAt σ b βL α) = P₀ + α • P₁ := by
    rw [show roundCycAt σ b βL α = _ from funext (roundCycAt_base σ b β α), tensMat_add_smul]
  have hAtOne : (t - 1) * H < rightRank (P₀ + P₁) := by
    have he := hCyc 1
    rw [roundCycAt_one, one_smul] at he
    exact he ▸ hβRank
  have hpow : σ ^ H = 1 := by
    change σ ^ (h + 1) = 1
    exact hσ ▸ pow_orderOf_eq_one σ
  let M := cycBlocks σ hpow C c
  let f := (cycS (cycRho (G z) σ) (m := h)).subtype
  have hflat : flatMat (M.map f) = affZ P₀ P₁ := flatMat_cycBlocks σ hpow C c
  let sq := roundSquareS O z sc gal x e m n H t T trial
  let check := fun k state => decide (k * H ≤
    roundSqRankS O z sc (roundCycS F z gal x (trial (roundSqRead (n + T) state (2 * t))) e H)
      e m n H T k state)
  have hCheck {k : ℕ} {state : List Bool} (R S : Fin k → Fin n) (hk : k ≤ t)
      (hRS : roundSqMatches (n + T) state R S) :
      check k state = true ↔ k * Fintype.card (Fin H) ≤ rightRank
        (wholeSub (P₀ + A (roundSqRead (n + T) state (2 * t)) • P₁) R S) := by
    unfold check gal x
    rw [decide_eq_true_eq, hTrial, roundCycS_eq, Fintype.card_fin,
      roundSqRankS_eq O z sys Qi h₁ h₂ CT hC state R S hRS (hD k (hk.trans ht)), hCyc]
  obtain ⟨R, S, hRS, hSquare⟩ := roundSqRunS_spec f M P₀ P₁ hflat A ha'
    (by simpa only [Fintype.card_fin] using hT) (by simp) ht
    (by simpa only [Fintype.card_fin] using hAtOne) check hCheck
  change roundSqMatches (n + T) sq R S at hRS
  let α := A (roundSqRead (n + T) sq (2 * t))
  let Y₀ := roundCycAt (e := e) σ b βL α
  have hY₀ : t * H ≤ rightRank (wholeSub (tensMat CT Y₀) R S) := by
    rw [show tensMat CT Y₀ = _ from hCyc α]
    change t * Fintype.card (Fin H) ≤ rightRank (wholeSub (P₀ + α • P₁) R S) at hSquare
    rwa [Fintype.card_fin] at hSquare
  obtain ⟨β', hβ'Code, hβ'Rank⟩ := roundEntryMove_spec O z sys Qi h₁ h₂ CT hC a ha trial hTrial
    sq R S hRS (hD t ht) ((Nat.mul_le_mul_right H ht).trans_lt hT) Y₀ hY₀
  let Y' := roundEntry (e := e) (h := H) β'
  refine ⟨Y', ?_, ?_⟩
  · unfold roundTowerS
    rw [roundGalS_matEnc σ b basis frob hBasis hFrob]
    let x₀ := roundCoeffsS O z sc (subCode F z e H YT) gal e m n H t T trial
    change roundEntriesS O z sc gal x₀ (roundSquareS O z sc gal x₀ e m n H t T trial)
      e m n H t T trial = _
    rw [show x₀ = x from hβ]
    change roundEntriesS O z sc gal x sq e m n H t T trial = _
    unfold roundEntriesS gal x
    rw [hTrial, roundCycS_eq]
    exact hβ'Code.trans (subCode_roundEntry F z e H _).symm
  · have he : wholeSub (tensMat CT (roundEntry (h := H) (fun i => algebraMap K (F.K z) (β' i))))
        R S = (wholeSub (tensMat C Y') R S).map (extendD (F.K z) (G z)) := by
      change wholeSub (tensMat CT (fun f => (Y' f).map (algebraMap K (F.K z)))) R S = _
      rw [tensMat_extC C Y']
      rfl
    rw [he, rightRank_map_ringHom] at hβ'Rank
    exact ⟨t, R, S, le_rfl, ker_of_card_le_rightRank _ (by
      simpa only [Fintype.card_prod, Fintype.card_fin, wholeSub] using hβ'Rank)⟩

end Counting.FPNormRank
