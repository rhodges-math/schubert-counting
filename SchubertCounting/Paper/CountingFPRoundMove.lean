module

public import SchubertCounting.FPLinearAlgebra.GaussJordanFP

/-!
# Replacing coefficients by trial scalars

Each step tests the same bounded list of scalars in one coordinate. Its invariant is stated for
any test that stays true for at least one of the trials at each step.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming

/-- A code with one block replaced. All output blocks have width `W`. -/
def roundSet (W d i : ℕ) (s a : List Bool) : List Bool :=
  (List.range d).flatMap fun j => if j = i then fitTo W a else blockOf W s j

/-- Replacing one block keeps the length `d W`. -/
@[simp] theorem length_roundSet (W d i : ℕ) (s a : List Bool) :
    (roundSet W d i s a).length = d * W := by
  apply length_flatMap_range_const
  intro j
  split_ifs <;> simp

/-- Replacing a block in a vector code changes the corresponding coordinate. -/
theorem roundSet_vecEnc (F : FieldCode) (z : List Bool) (x : ℕ → F.K z)
    (d i : ℕ) (a : F.K z) :
    roundSet (F.w z) d i (F.vecEnc z x d) (F.enc z a) =
      F.vecEnc z (Function.update x i a) d := by
  unfold roundSet FieldCode.vecEnc
  refine List.flatMap_congr fun j hj => ?_
  have h := F.blockOf_vecEnc z x (List.mem_range.mp hj)
  change blockOf (F.w z) (F.vecEnc z x d) j = _ at h
  change (if j = i then fitTo (F.w z) (F.enc z a) else
    blockOf (F.w z) (F.vecEnc z x d) j) = _
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl, fitTo_of_length (F.length_enc z a), Function.update_self]
  · rw [ite_eq_right he, h, Function.update_of_ne he]

/-- Replacing a block is polynomial-time. -/
theorem roundSet_FP {W D I : List Bool → ℕ} {S A : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hS : S ∈ FP) (hA : A ∈ FP) :
    (fun q => roundSet (W q) (D q) (I q) (S q) (A q)) ∈ FP := by
  apply flatMap_range_mem_FP' hD
  exact FPPred.ite_mem_FP (FPPred.eq UnaryFn.idx (hI.comp pairFst_mem_FP))
    (fitTo_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hA))
    (blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hS) UnaryFn.idx)

/-- One move picks the first scalar passing the test. -/
def roundMoveStep (W d T i : ℕ) (trial : ℕ → List Bool) (test : List Bool → Bool)
    (s : List Bool) : List Bool :=
  let j := firstIdx (fun j => test (roundSet W d i s (trial j)) = true) T
  roundSet W d i s (trial j)

/-- Move all `d` coordinates, in their stored order. -/
def roundMoveS (W d T : ℕ) (trial : ℕ → List Bool) (test : List Bool → Bool)
    (s : List Bool) : List Bool :=
  loopN (fun i s => roundMoveStep W d T i trial test s) d (fitTo (d * W) s)

/-- The trial loop preserves the test and replaces every coordinate by a trial scalar. -/
theorem roundMoveS_spec (F : FieldCode) (z : List Bool) (d T : ℕ) (a : ℕ → F.K z)
    (G : (ℕ → F.K z) → Prop) (test : List Bool → Bool)
    (hTest : ∀ x, test (F.vecEnc z x d) = true ↔ G x)
    (hTrial : ∀ i < d, ∀ x, G x → ∃ j < T, G (Function.update x i (a j)))
    (x : ℕ → F.K z) (hx : G x) :
    ∃ v : ℕ → F.K z,
      roundMoveS (F.w z) d T (fun j => F.enc z (a j)) test (F.vecEnc z x d) =
        F.vecEnc z v d ∧ G v ∧ ∀ i < d, ∃ j < T, v i = a j := by
  let step := fun i s => roundMoveStep (F.w z) d T i (fun j => F.enc z (a j)) test s
  have hloop (k : ℕ) (hk : k ≤ d) :
      ∃ v : ℕ → F.K z, loopN step k (F.vecEnc z x d) = F.vecEnc z v d ∧
        G v ∧ ∀ i < k, ∃ j < T, v i = a j := by
    induction k with
    | zero => exact ⟨x, rfl, hx, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ k ih =>
      have hl : k < d := hk
      obtain ⟨v, hv, hG, hprev⟩ := ih (Nat.le_of_lt hl)
      rw [loopN_succ, hv]
      let pass := fun j => test (roundSet (F.w z) d k (F.vecEnc z v d) (F.enc z (a j))) = true
      have hp (j) : pass j ↔ G (Function.update v k (a j)) := by
        unfold pass
        rw [roundSet_vecEnc, hTest]
      let j := firstIdx pass T
      obtain ⟨l, hlT, hGl⟩ := hTrial k hl v hG
      have hj : j < T := firstIdx_lt_iff.mpr ⟨l, hlT, (hp l).mpr hGl⟩
      refine ⟨Function.update v k (a j), roundSet_vecEnc F z v d k (a j),
        (hp j).mp (firstIdx_spec hj), fun i hi => ?_⟩
      by_cases he : i = k
      · subst i
        exact ⟨j, hj, Function.update_self ..⟩
      · rw [Function.update_of_ne he]
        exact hprev i (by omega)
  unfold roundMoveS
  rw [fitTo_of_length (F.length_vecEnc z x d)]
  exact hloop d le_rfl

section Time

variable {W D T : List Bool → ℕ} {Trial : List Bool → ℕ → List Bool}
  {Test : List Bool → List Bool → Bool}
  (hTrial : ∀ {Z : List Bool → List Bool} {I : List Bool → ℕ}, Z ∈ FP → UnaryFn I →
    (fun q => Trial (Z q) (I q)) ∈ FP)
  (hTest : ∀ {Z S : List Bool → List Bool}, Z ∈ FP → S ∈ FP →
    (fun q => [Test (Z q) (S q)]) ∈ FP)

include hTrial hTest

/-- One move uses only a polynomial-time bounded search and one block replacement. -/
theorem roundMoveStep_FP {Z S : List Bool → List Bool} {I : List Bool → ℕ}
    (hW : UnaryFn W) (hD : UnaryFn D) (hT : UnaryFn T) (hZ : Z ∈ FP) (hS : S ∈ FP)
    (hI : UnaryFn I) :
    (fun q => roundMoveStep (W (Z q)) (D (Z q)) (T (Z q)) (I q)
      (Trial (Z q)) (Test (Z q)) (S q)) ∈ FP := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hCand := roundSet_FP (hW.comp hZ') (hD.comp hZ') (hI.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hS) (hTrial hZ' UnaryFn.idx)
  have hFind := unary_firstIdx_bool (hT.comp hZ)
    (g := fun q j => Test (Z q) (roundSet (W (Z q)) (D (Z q)) (I q) (S q) (Trial (Z q) j)))
    (hTest hZ' hCand)
  exact roundSet_FP (hW.comp hZ) (hD.comp hZ) hI hS (hTrial hZ hFind)

/-- Moving all the coordinates is polynomial-time. -/
theorem roundMoveS_FP {S : List Bool → List Bool} (hW : UnaryFn W) (hD : UnaryFn D)
    (hT : UnaryFn T) (hS : S ∈ FP) :
    (fun q => roundMoveS (W q) (D q) (T q) (Trial q) (Test q) (S q)) ∈ FP := by
  apply loopN_mem_FP (ℓ := fun q => D q * W q)
    (roundMoveStep_FP hTrial hTest hW hD hT ctx₂_mem_FP
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) UnaryFn.idx)
    (fitTo_mem_FP (hD.mul hW) hS) hD (hD.mul hW)
  · intro z i s _
    exact length_roundSet ..
  · intro z
    exact length_fitTo ..

end Time

end Counting.FPNormRank
