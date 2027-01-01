module

public import SchubertCounting.Paper.CountingFPRoundCode
public import SchubertCounting.Paper.CountingFPRoundSquareSpec
public import SchubertCounting.Paper.CountingFPRoundEntry

/-!
# Cyclic coefficient and ordinary entry traces

The first and last loops move coefficients or entries without crossing the relevant rank
threshold. Their output vectors consist of images of base-field scalars.
-/

@[expose] public section

namespace Counting.FPNormRank

open FPLinearAlgebra SkewFields SkewFP Matrix

section Move

variable {K Fld : Type*} [Field K] [Field Fld] [Algebra K Fld] {d T : ℕ}
  (a : ℕ → K)

/-- Extend a vector of trial choices to a base-field vector. Its values outside the stored
range are unused. -/
theorem exists_round_preimage (x : ℕ → Fld)
    (hx : ∀ i < d, ∃ j < T, x i = algebraMap K Fld (a j)) :
    ∃ y : ℕ → K, ∀ i < d, x i = algebraMap K Fld (y i) := by
  classical
  refine ⟨fun i => if hi : i < d then a (Classical.choose (hx i hi)) else 0, fun i hi => ?_⟩
  simp only [dite_eq_left hi]
  exact (Classical.choose_spec (hx i hi)).2

end Move

section Model

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
  (z : List Bool) {e m n h : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)

include h₁ h₂ hC in
/-- The state-form rank query computes the rank of the selected whole-block square. -/
theorem roundSqRankS_eq {T k : ℕ} (s : List Bool) (R S : Fin k → Fin n)
    (hRS : roundSqMatches (n + T) s R S) (hD : widthD (G z) (e * (m * h) + k * h) ≤ D z)
    (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z)) :
    roundSqRankS O z (sysListCode F z (G z) m n sys) (subCode F z e h Y)
      e m n h T k s = rightRank (wholeSub (tensMat C Y) R S) :=
  roundRestrictRankS_eq O z sys Qi h₁ h₂ C hC Y R S _ _ hRS.1 hRS.2 hD

end Model

section Coeff

variable {K : Type*} [Field K] {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
  (z : List Bool) [Algebra K (F.K z)] {e m n h : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  (σ : F.K z ≃ₐ[K] F.K z) (b : Module.Basis (Fin (h + 1)) K (F.K z))
  (hσ : orderOf σ = h + 1) {T t : ℕ} (a : ℕ → K)
  (ha : Set.InjOn a (Set.Iio T)) (trial : ℕ → List Bool)
  (hTrial : ∀ i, trial i = F.enc z (algebraMap K (F.K z) (a i)))

include h₁ h₂ hC hσ ha hTrial in
/-- The cyclic coefficient loop retains the rank threshold and puts all coefficients in
the base field. -/
theorem roundCoeffsS_spec (Y : Fin e → Matrix (Fin (h + 1)) (Fin (h + 1)) (F.K z))
    (hD : widthD (G z) (e * (m * (h + 1)) + n * (h + 1)) ≤ D z)
    (hT : (t - 1) * (h + 1) + 1 < T)
    (hY : (t - 1) * (h + 1) + 1 ≤ rightRank (tensMat C Y)) :
    ∃ β : ℕ → K,
      roundCoeffsS O z (sysListCode F z (G z) m n sys) (subCode F z e (h + 1) Y)
          (F.matEnc z (roundGalAt σ b) (h + 1) (h + 1)) e m n (h + 1) t T trial =
        F.vecEnc z (fun i => algebraMap K (F.K z) (β i)) (e * ((h + 1) * (h + 1))) ∧
      (t - 1) * (h + 1) + 1 ≤ rightRank
        (tensMat C (roundCyc σ b (fun i => algebraMap K (F.K z) (β i)))) := by
  let H := h + 1
  let d := e * (H * H)
  let gal := F.matEnc z (roundGalAt σ b) H H
  let sc := sysListCode F z (G z) m n sys
  let A := fun i => algebraMap K (F.K z) (a i)
  let good := fun x => (t - 1) * H + 1 ≤ rightRank (tensMat C (roundCyc σ b x))
  let test := fun x => decide ((t - 1) * H + 1 ≤
    normRankS O z sc e m n H (roundCycS F z gal x (F.one z) e H))
  have ht (x : ℕ → F.K z) : test (F.vecEnc z x d) = true ↔ good x := by
    unfold test good gal sc d H
    rw [decide_eq_true_eq, F.one_eq, roundCycS_eq, roundCycAt_one,
      normRankS_eq O z sys Qi h₁ h₂ C hC _ hD]
  have ha' : Set.InjOn A (Set.Iio T) := fun i hi j hj he =>
    ha hi hj ((algebraMap K (F.K z)).injective he)
  have hStep : ∀ i < d, ∀ x, good x → ∃ j < T, good (Function.update x i (A j)) :=
    fun i hi x hx => exists_roundCyc_update σ b C A ha' hT x hi hx
  have hInit : good (roundSolved σ b Y) := by
    simpa only [good, roundCyc_solved σ b Y hσ] using hY
  obtain ⟨x, hx, hxG, hxT⟩ := roundMoveS_spec F z d T A good test ht hStep _ hInit
  obtain ⟨β, hβ⟩ := exists_round_preimage a x hxT
  have hCode : roundCoeffsS O z sc (subCode F z e H Y) gal e m n H t T trial =
      F.vecEnc z x d := by
    unfold roundCoeffsS
    rw [show trial = _ from funext hTrial, roundSolveS_eq σ b Y hσ]
    exact hx
  refine ⟨β, hCode.trans ?_, ?_⟩
  · exact List.flatMap_congr fun i hi => congrArg (F.enc z) (hβ i (List.mem_range.mp hi))
  · have he : roundCyc (e := e) σ b x = roundCyc σ b (fun i => algebraMap K (F.K z) (β i)) := by
      funext f
      ext p q
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hβ _ (roundSlot_lt f.isLt (p - q).isLt l.isLt)]
    simpa only [good, he] using hxG

end Coeff

section Entry

variable {K : Type*} [Field K] {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
  (z : List Bool) [Algebra K (F.K z)] {e m n h T t : ℕ}
  (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
  (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
  (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
  (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
  (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
  (a : ℕ → K) (ha : Set.InjOn a (Set.Iio T)) (trial : ℕ → List Bool)
  (hTrial : ∀ i, trial i = F.enc z (algebraMap K (F.K z) (a i)))

include h₁ h₂ hC ha hTrial in
/-- The last coordinate loop keeps the selected square full-rank and returns only
base-field entries. -/
theorem roundEntryMove_spec (s : List Bool) (R S : Fin t → Fin n)
    (hRS : roundSqMatches (n + T) s R S) (hD : widthD (G z) (e * (m * h) + t * h) ≤ D z)
    (hT : t * h < T) (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
    (hY : t * h ≤ rightRank (wholeSub (tensMat C Y) R S)) :
    ∃ β : ℕ → K,
      roundMoveS (F.w z) (e * (h * h)) T trial
          (fun ys => decide (t * h ≤ roundSqRankS O z (sysListCode F z (G z) m n sys) ys
            e m n h T t s)) (subCode F z e h Y) =
        F.vecEnc z (fun i => algebraMap K (F.K z) (β i)) (e * (h * h)) ∧
      t * h ≤ rightRank
        (wholeSub (tensMat C (roundEntry (h := h) (fun i => algebraMap K (F.K z) (β i))))
          R S) := by
  let d := e * (h * h)
  let A := fun i => algebraMap K (F.K z) (a i)
  let good := fun (x : ℕ → F.K z) =>
    t * h ≤ rightRank (wholeSub (tensMat C (roundEntry (h := h) x)) R S)
  let test := fun ys => decide (t * h ≤ roundSqRankS O z (sysListCode F z (G z) m n sys) ys
    e m n h T t s)
  have ht (x : ℕ → F.K z) : test (F.vecEnc z x d) = true ↔ good x := by
    unfold test good d
    rw [decide_eq_true_eq, ← subCode_roundEntry,
      roundSqRankS_eq O z sys Qi h₁ h₂ C hC s R S hRS hD]
  have ha' : Set.InjOn A (Set.Iio T) := fun i hi j hj he =>
    ha hi hj ((algebraMap K (F.K z)).injective he)
  have hStep : ∀ i < d, ∀ x, good x → ∃ j < T, good (Function.update x i (A j)) :=
    fun i hi x hx => exists_roundEntry_update C R S A ha' hT x hi hx
  have hInit : good (roundEntryVals Y) := by simpa only [good, roundEntry_vals] using hY
  obtain ⟨x, hx, hxG, hxT⟩ := roundMoveS_spec F z d T A good test ht hStep _ hInit
  obtain ⟨β, hβ⟩ := exists_round_preimage a x hxT
  have hCode : roundMoveS (F.w z) d T trial test (subCode F z e h Y) = F.vecEnc z x d := by
    rw [show trial = _ from funext hTrial, ← show roundEntry (roundEntryVals Y) = Y from
      roundEntry_vals Y, subCode_roundEntry]
    exact hx
  refine ⟨β, hCode.trans ?_, ?_⟩
  · exact List.flatMap_congr fun i hi => congrArg (F.enc z) (hβ i (List.mem_range.mp hi))
  · have he : roundEntry (e := e) (h := h) x =
      roundEntry (fun i => algebraMap K (F.K z) (β i)) := by
      funext f
      ext p q
      apply hβ
      exact roundSlot_lt f.isLt p.isLt q.isLt
    simpa only [good, he] using hxG

end Entry

end Counting.FPNormRank
