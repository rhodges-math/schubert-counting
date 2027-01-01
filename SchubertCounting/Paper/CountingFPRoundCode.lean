module

public import SchubertCounting.Paper.CountingFPRoundCyclic
public import SchubertCounting.Paper.CountingFPRoundMove
public import SchubertCounting.Paper.CountingFPRoundRestrict
public import SchubertCounting.Paper.CountingFPRoundSquareCode

/-!
# The three coded stages of rounding

Move the cyclic coefficients into the base field, select an invertible square by trial
specializations, and move the entries of the specialized substitution into the base field.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- Move cyclic coefficients while maintaining rank above `(t - 1)h` at scalar `1`. -/
def roundCoeffsS (z σs ys gal : List Bool) (e m n h t T : ℕ)
    (trial : ℕ → List Bool) : List Bool :=
  roundMoveS (F.w z) (e * (h * h)) T trial
    (fun x => decide ((t - 1) * h + 1 ≤
      normRankS O z σs e m n h (roundCycS F z gal x (F.one z) e h)))
    (roundSolveS F z ys gal e h)

/-- Rank on the square of whole blocks described by the state `s`. -/
def roundSqRankS (z σs ys : List Bool) (e m n h T k : ℕ) (s : List Bool) : ℕ :=
  roundRestrictRankS O z σs e m n h k ys
    (fun i => roundSqRead (n + T) s (2 * i))
    (fun i => roundSqRead (n + T) s (2 * i + 1))

/-- Grow a square by testing the cyclic substitutions at the trial scalars. -/
def roundSquareS (z σs gal x : List Bool) (e m n h t T : ℕ)
    (trial : ℕ → List Bool) : List Bool :=
  roundSqRunS n T t fun k s => decide (k * h ≤
    roundSqRankS O z σs (roundCycS F z gal x (trial (roundSqRead (n + T) s (2 * t))) e h)
      e m n h T k s)

/-- After keeping the successful specialization, move the entries into the base field. -/
def roundEntriesS (z σs gal x s : List Bool) (e m n h t T : ℕ)
    (trial : ℕ → List Bool) : List Bool :=
  roundMoveS (F.w z) (e * (h * h)) T trial
    (fun ys => decide (t * h ≤ roundSqRankS O z σs ys e m n h T t s))
    (roundCycS F z gal x (trial (roundSqRead (n + T) s (2 * t))) e h)

/-- The rounding algorithm in the tower. Its final entries are images of base scalars. -/
def roundTowerS (z σs ys : List Bool) (e m n h t T : ℕ) (trial basis : ℕ → List Bool)
    (frob : List Bool → List Bool) : List Bool :=
  let gal := roundGalS F z h basis frob
  let x := roundCoeffsS O z σs ys gal e m n h t T trial
  let s := roundSquareS O z σs gal x e m n h t T trial
  roundEntriesS O z σs gal x s e m n h t T trial

section Time

variable (hG : UnaryFn G) (hD : UnaryFn D)
  {Trial : List Bool → ℕ → List Bool}
  (hTrial : ∀ {Z : List Bool → List Bool} {I : List Bool → ℕ}, Z ∈ FP → UnaryFn I →
    (fun q => Trial (Z q) (I q)) ∈ FP)

include hG hD

include hTrial in
/-- Moving the cyclic coefficients into the base field takes polynomial time. -/
theorem roundCoeffsS_FP {Z X Y Gal : List Bool → List Bool}
    {E M N H Goal T : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hGal : Gal ∈ FP) (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N)
    (hH : UnaryFn H) (hGoal : UnaryFn Goal) (hT : UnaryFn T) :
    (fun q => roundCoeffsS O (Z q) (X q) (Y q) (Gal q) (E q) (M q) (N q) (H q) (Goal q) (T q)
      (Trial q)) ∈ FP := by
  let test := fun q x => decide ((Goal q - 1) * H q + 1 ≤
    normRankS O (Z q) (X q) (E q) (M q) (N q) (H q)
      (roundCycS F (Z q) (Gal q) x (F.one (Z q)) (E q) (H q)))
  have hTest {Q S : List Bool → List Bool} (hQ : Q ∈ FP) (hS : S ∈ FP) :
      (fun q => [test (Q q) (S q)]) ∈ FP := by
    have hz := mem_FP_comp hQ hZ
    have hy := roundCycS_FP (F := F) hz (mem_FP_comp hQ hGal) hS (F.one_FP' hz)
      (hE.comp hQ) (hH.comp hQ)
    exact (FPPred.le
      ((((hGoal.sub (UnaryFn.const 1)).mul hH).add (UnaryFn.const 1)).comp hQ)
      (normRankS_unary O hG hD hz (mem_FP_comp hQ hX) hy (hE.comp hQ) (hM.comp hQ)
        (hN.comp hQ) (hH.comp hQ))).flag_mem_FP
  exact roundMoveS_FP hTrial hTest (F.w_unary.comp hZ) (hE.mul (hH.mul hH)) hT
    (roundSolveS_FP (F := F) hZ hY hGal hE hH)

/-- The rank of a coded whole-block square is computed in polynomial time. -/
theorem roundSqRankS_unary {Z X Y State : List Bool → List Bool}
    {E M N H T K : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hS : State ∈ FP) (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N)
    (hH : UnaryFn H) (hT : UnaryFn T) (hK : UnaryFn K) :
    UnaryFn fun q => roundSqRankS O (Z q) (X q) (Y q) (E q) (M q) (N q) (H q) (T q) (K q)
      (State q) := by
  have hw := (hN.add hT).comp pairFst_mem_FP
  have hs := mem_FP_comp pairFst_mem_FP hS
  have hr {I : List Bool → ℕ} (hi : UnaryFn I) :
      UnaryFn fun q => roundSqRead (N (pairFst q) + T (pairFst q)) (State (pairFst q)) (2 * I q) :=
    roundSqRead_unary hw hs ((UnaryFn.const 2).mul hi)
  have hc {I : List Bool → ℕ} (hi : UnaryFn I) :
      UnaryFn fun q =>
        roundSqRead (N (pairFst q) + T (pairFst q)) (State (pairFst q)) (2 * I q + 1) :=
    roundSqRead_unary hw hs (((UnaryFn.const 2).mul hi).add (UnaryFn.const 1))
  exact normRankS_unary O hG hD hZ
    (roundRestrictCode_FP hZ hX (hG.comp hZ) hE hM hN hK @hr @hc) hY hE hM hK hH

include hTrial in
/-- Growing the square of whole blocks takes polynomial time. -/
theorem roundSquareS_FP {Z X Gal Coeff : List Bool → List Bool}
    {E M N H Goal T : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hGal : Gal ∈ FP)
    (hCoeff : Coeff ∈ FP) (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N)
    (hH : UnaryFn H) (hGoal : UnaryFn Goal) (hT : UnaryFn T) :
    (fun q => roundSquareS O (Z q) (X q) (Gal q) (Coeff q) (E q) (M q) (N q) (H q) (Goal q) (T q)
      (Trial q)) ∈ FP := by
  let test := fun q k s => decide (k * H q ≤
    roundSqRankS O (Z q) (X q)
      (roundCycS F (Z q) (Gal q) (Coeff q) (Trial q (roundSqRead (N q + T q) s (2 * Goal q)))
        (E q) (H q)) (E q) (M q) (N q) (H q) (T q) k s)
  have hTest {Q S : List Bool → List Bool} {I : List Bool → ℕ}
      (hQ : Q ∈ FP) (hS : S ∈ FP) (hI : UnaryFn I) : (fun q => [test (Q q) (I q) (S q)]) ∈ FP := by
    have hread := roundSqRead_unary ((hN.add hT).comp hQ) hS
      (((UnaryFn.const 2).mul hGoal).comp hQ)
    have hz := mem_FP_comp hQ hZ
    have hy := roundCycS_FP (F := F) hz (mem_FP_comp hQ hGal) (mem_FP_comp hQ hCoeff)
      (hTrial hQ hread) (hE.comp hQ) (hH.comp hQ)
    exact (FPPred.le (hI.mul (hH.comp hQ)) (roundSqRankS_unary O hG hD hz
      (mem_FP_comp hQ hX) hy hS (hE.comp hQ) (hM.comp hQ) (hN.comp hQ) (hH.comp hQ)
      (hT.comp hQ) hI)).flag_mem_FP
  exact roundSqRunS_FP hN hT hGoal hTest

include hTrial in
/-- Moving the entries of the specialized substitution into the base field takes polynomial time. -/
theorem roundEntriesS_FP {Z X Gal Coeff State : List Bool → List Bool}
    {E M N H Goal T : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hGal : Gal ∈ FP)
    (hCoeff : Coeff ∈ FP) (hS : State ∈ FP) (hE : UnaryFn E) (hM : UnaryFn M)
    (hN : UnaryFn N) (hH : UnaryFn H) (hGoal : UnaryFn Goal) (hT : UnaryFn T) :
    (fun q => roundEntriesS O (Z q) (X q) (Gal q) (Coeff q) (State q)
      (E q) (M q) (N q) (H q) (Goal q) (T q) (Trial q)) ∈ FP := by
  let test := fun q y => decide (Goal q * H q ≤ roundSqRankS O (Z q) (X q) y
    (E q) (M q) (N q) (H q) (T q) (Goal q) (State q))
  have hTest {Q Y : List Bool → List Bool} (hQ : Q ∈ FP) (hY : Y ∈ FP) :
      (fun q => [test (Q q) (Y q)]) ∈ FP :=
    (FPPred.le ((hGoal.mul hH).comp hQ)
      (roundSqRankS_unary O hG hD (mem_FP_comp hQ hZ) (mem_FP_comp hQ hX) hY
        (mem_FP_comp hQ hS) (hE.comp hQ) (hM.comp hQ) (hN.comp hQ)
        (hH.comp hQ) (hT.comp hQ) (hGoal.comp hQ))).flag_mem_FP
  have hread := roundSqRead_unary (hN.add hT) hS ((UnaryFn.const 2).mul hGoal)
  exact roundMoveS_FP hTrial hTest (F.w_unary.comp hZ) (hE.mul (hH.mul hH)) hT
    (roundCycS_FP (F := F) hZ hGal hCoeff (hTrial id_mem_FP hread) hE hH)

include hTrial in
/-- The three stages are polynomial-time over the coded tower and trial family. -/
theorem roundTowerS_FP {Z X Y : List Bool → List Bool}
    {Basis : List Bool → ℕ → List Bool} {Frob : List Bool → List Bool → List Bool}
    {E M N H Goal T : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H)
    (hGoal : UnaryFn Goal) (hT : UnaryFn T)
    (hBasis : ∀ {Q : List Bool → List Bool} {I : List Bool → ℕ}, Q ∈ FP → UnaryFn I →
      (fun q => Basis (Q q) (I q)) ∈ FP)
    (hFrob : ∀ {Q S : List Bool → List Bool}, Q ∈ FP → S ∈ FP →
      (fun q => Frob (Q q) (S q)) ∈ FP) :
    (fun q => roundTowerS O (Z q) (X q) (Y q) (E q) (M q) (N q) (H q) (Goal q) (T q)
      (Trial q) (Basis q) (Frob q)) ∈ FP := by
  have hGal := roundGalS_FP (F := F) hFrob hZ id_mem_FP hH hBasis
  have hc := roundCoeffsS_FP O hG hD hTrial hZ hX hY hGal hE hM hN hH hGoal hT
  have hs := roundSquareS_FP O hG hD hTrial hZ hX hGal hc hE hM hN hH hGoal hT
  exact roundEntriesS_FP O hG hD hTrial hZ hX hGal hc hs hE hM hN hH hGoal hT

end Time

end Counting.FPNormRank
