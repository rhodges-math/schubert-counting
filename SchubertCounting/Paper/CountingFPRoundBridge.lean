module

public import SchubertCounting.Paper.CountingFPRoundCode
public import SchubertCounting.Paper.CountingFPRoundEntry
public import SchubertCounting.Paper.CountingFPMapLin

/-!
# Rounding as a base-field code function

Lift the input systems and substitution to the coded cyclic extension. Round there, then
recover the base-field coordinates of the output.
-/

@[expose] public section

namespace Counting.FPNormRank

open Complexity FPLinearAlgebra LinearProgramming SkewFields SkewFP Matrix

/-- The base-field rounding callback. It computes entirely on codes. -/
def normRoundS (B : FieldCode) {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
    (z₀ z σs ys : List Bool) (e m n h t T : ℕ)
    (up down : List Bool → List Bool) (trial basis : ℕ → List Bool)
    (frob : List Bool → List Bool) : List Bool :=
  let x := roundMapCodes (B.w z₀) (e * sysLen (G z) m n) up σs
  let y := roundMapCodes (B.w z₀) (e * (h * h)) up ys
  let y' := roundTowerS O z x y e m n h t T trial basis frob
  roundMapCodes (F.w z) (e * (h * h)) down y'

/-- Extending the scalar field entrywise lifts the coded coefficient systems. -/
theorem roundMapCodes_sysListCode (B F : FieldCode) (z₀ z : List Bool) {g e m n : ℕ}
    (φ : B.K z₀ →+* F.K z)
    (sys : Fin e → LinSystem (B.K z₀) (Fin g) (Fin m) (Fin n) (Fin n))
    (up : List Bool → List Bool) (hUp : ∀ a, up (B.enc z₀ a) = F.enc z (φ a)) :
    roundMapCodes (B.w z₀) (e * sysLen g m n) up (sysListCode B z₀ g m n sys) =
      sysListCode F z g m n (fun f => OptFP.mapLin φ (sys f)) := by
  unfold roundMapCodes sysListCode
  refine List.flatMap_congr fun i hi => ?_
  rw [blockOf_flatMap (fun _ => B.length_enc _ _) _ _ (List.mem_range.mp hi), hUp,
    OptFP.sysAt_mapLin]

private theorem yAt_round_map {K L : Type*} [Field K] [Field L] {e h : ℕ}
    (φ : K →+* L) (Y : Fin e → Matrix (Fin h) (Fin h) K) (f a b : ℕ) :
    yAt (fun i => (Y i).map φ) f a b = φ (yAt Y f a b) := by
  unfold yAt
  split_ifs
  · rfl
  · exact (map_zero φ).symm

/-- Lifting a base-field substitution code gives the extended substitution. -/
theorem roundMapCodes_subCode_up (B F : FieldCode) (z₀ z : List Bool) {e h : ℕ}
    (φ : B.K z₀ →+* F.K z) (Y : Fin e → Matrix (Fin h) (Fin h) (B.K z₀))
    (up : List Bool → List Bool) (hUp : ∀ a, up (B.enc z₀ a) = F.enc z (φ a)) :
    roundMapCodes (B.w z₀) (e * (h * h)) up (subCode B z₀ e h Y) =
      subCode F z e h (fun i => (Y i).map φ) := by
  unfold roundMapCodes subCode
  refine List.flatMap_congr fun i hi => ?_
  rw [blockOf_flatMap (fun _ => B.length_enc _ _) _ _ (List.mem_range.mp hi), hUp,
    yAt_round_map]

/-- Reading the base coordinates of the extended substitution restores the base code. -/
theorem roundMapCodes_subCode_down (B F : FieldCode) (z₀ z : List Bool) {e h : ℕ}
    (φ : B.K z₀ →+* F.K z) (Y : Fin e → Matrix (Fin h) (Fin h) (B.K z₀))
    (down : List Bool → List Bool) (hDown : ∀ a, down (F.enc z (φ a)) = B.enc z₀ a) :
    roundMapCodes (F.w z) (e * (h * h)) down (subCode F z e h (fun i => (Y i).map φ)) =
      subCode B z₀ e h Y := by
  unfold roundMapCodes subCode
  refine List.flatMap_congr fun i hi => ?_
  rw [blockOf_flatMap (fun _ => F.length_enc _ _) _ _ (List.mem_range.mp hi), yAt_round_map,
    hDown]

/-- The base-field callback has a polynomial-time code function when its field operations,
basis, trial scalars and coordinate transfers do. -/
theorem normRoundS_FP {B F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)
    (hG : UnaryFn G) (hD : UnaryFn D)
    {Z₀ Z X Y : List Bool → List Bool} {E M N H Goal T : List Bool → ℕ}
    {Up Down Frob : List Bool → List Bool → List Bool}
    {Trial Basis : List Bool → ℕ → List Bool}
    (hZ₀ : Z₀ ∈ FP) (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP)
    (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H)
    (hGoal : UnaryFn Goal) (hT : UnaryFn T)
    (hUp : ∀ {Q S : List Bool → List Bool}, Q ∈ FP → S ∈ FP → (fun q => Up (Q q) (S q)) ∈ FP)
    (hDown : ∀ {Q S : List Bool → List Bool},
      Q ∈ FP → S ∈ FP → (fun q => Down (Q q) (S q)) ∈ FP)
    (hTrial : ∀ {Q : List Bool → List Bool} {I : List Bool → ℕ}, Q ∈ FP → UnaryFn I →
      (fun q => Trial (Q q) (I q)) ∈ FP)
    (hBasis : ∀ {Q : List Bool → List Bool} {I : List Bool → ℕ}, Q ∈ FP → UnaryFn I →
      (fun q => Basis (Q q) (I q)) ∈ FP)
    (hFrob : ∀ {Q S : List Bool → List Bool},
      Q ∈ FP → S ∈ FP → (fun q => Frob (Q q) (S q)) ∈ FP) :
    (fun q => normRoundS B O (Z₀ q) (Z q) (X q) (Y q) (E q) (M q) (N q) (H q) (Goal q) (T q)
      (Up q) (Down q) (Trial q) (Basis q) (Frob q)) ∈ FP := by
  have hmn := hM.add hN
  have hSys : UnaryFn fun q => E q * sysLen (G (Z q)) (M q) (N q) :=
    hE.mul ((((UnaryFn.const 2).mul (hG.comp hZ)).add (UnaryFn.const 1)).mul (hmn.mul hmn))
  have hb := B.w_unary.comp hZ₀
  have hLen := hE.mul (hH.mul hH)
  have hx := roundMapCodes_FP hb hSys id_mem_FP hX hUp
  have hy := roundMapCodes_FP hb hLen id_mem_FP hY hUp
  have hRound := roundTowerS_FP O hG hD hTrial hZ hx hy hE hM hN hH hGoal hT hBasis hFrob
  exact roundMapCodes_FP (F.w_unary.comp hZ) hLen id_mem_FP hRound hDown

end Counting.FPNormRank
