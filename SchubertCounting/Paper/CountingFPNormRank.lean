module

public import SchubertCounting.Paper.CountingFPNormRankCode

/-!
# The rank queries of the normalized-rank algorithm and of the leading-data test

Over a coded field `K` with polynomial-time canonical arithmetic (`Counting.SkewFP.CanonOps`),
the rank algorithm for systems affine in the signed letters, applied to the code of the system of
`M(Y) = ∑_f C_f ⊗ Y_f`, gives the rank of `M(Y)` over `𝔻_K` from the codes of the systems of the
`C_f` and of `Y` (`Counting.FPNormRank.normRankS`). This is the subroutine `NormRankOps.rk` of the
algorithm
for the maximum normalized rank. The same rank decides invertibility of a square output, the query
`invH0` of the leading-data test, which tests invertibility of `H_0`
(`Counting.FPNormRank.normInvS`).

* `Counting.FPNormRank.normRankS_eq`: `normRankS` is `rank M(Y)` over `𝔻_K`, when the code width
  covers the
  system of `M(Y)`;
* `Counting.FPNormRank.normRankS_unary`: `normRankS` is polynomial-time;
* `Counting.FPNormRank.withNormRank`, `Counting.FPNormRank.withNormRank_spec`: subroutines meeting
  `NormRankOps.Spec` keep meeting it when the rank is taken from `normRankS` on the sizes the code
  width
  covers;
* `Counting.FPNormRank.normInvS_iff`, `Counting.FPNormRank.normInvS_FP`: the invertibility test.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields FPLinearAlgebra LinearProgramming Complexity Matrix SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ}

/-- **The rank of `M(Y)` on codes**: the system rank algorithm on the code of the system of
`M(Y)`. -/
def normRankS (O : CanonOps F G D) (z σs : List Bool) (e m n h : ℕ) (ys : List Bool) : ℕ :=
  O.rankS z (tensCode F z σs ys (G z) e m n h) (e * (m * h)) (n * h) (n * h)

/-- **`normRankS` is the rank of `M(Y)` over `𝔻_K`.** The `C_f` are the outputs of the systems
`sys f` (`C_f Q_f⁻¹ B_f`, `Q_f` invertible), and the code width covers the system of `M(Y)`. -/
theorem normRankS_eq (O : CanonOps F G D) (z : List Bool) {e m n h : ℕ}
    (sys : Fin e → LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin n) (Fin n))
    (Qi : Fin e → Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) 0))
    (h₁ : ∀ f, (sys f).square 0 * Qi f = 1) (h₂ : ∀ f, Qi f * (sys f).square 0 = 1)
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z)))
    (hC : ∀ f, (C f).map (skewInc _ _) = (sys f).outMat 0 * Qi f * (sys f).inMat 0)
    (Y : Fin e → Matrix (Fin h) (Fin h) (F.K z))
    (hD : widthD (G z) (e * (m * h) + n * h) ≤ D z) :
    normRankS O z (sysListCode F z (G z) m n sys) e m n h (subCode F z e h Y) =
      rightRank (tensMat C Y) := by
  rw [normRankS, tensCode_eq, O.rankS_eq (tensSys sys Y) hD (square_tensSys_mul sys Y Qi h₁)
    (mul_square_tensSys sys Y Qi h₂)]
  exact rank_tensSys sys Y Qi C hC

/-- **`normRankS` is polynomial-time**, given polynomial-time canonical arithmetic and code
width. -/
theorem normRankS_unary (O : CanonOps F G D) (hG : UnaryFn G) (hD : UnaryFn D)
    {Z Sg Ys : List Bool → List Bool} {E M N H : List Bool → ℕ} (hZ : Z ∈ FP) (hS : Sg ∈ FP)
    (hY : Ys ∈ FP) (hE : UnaryFn E) (hM : UnaryFn M) (hN : UnaryFn N) (hH : UnaryFn H) :
    UnaryFn fun q => normRankS O (Z q) (Sg q) (E q) (M q) (N q) (H q) (Ys q) :=
  O.rankS_unary hG hD hZ (tensCode_FP hZ hS hY (hG.comp hZ) hE hM hN hH)
    (hE.mul (hM.mul hH)) (hN.mul hH) (hN.mul hH)

/-- **The rank subroutine of the normalized-rank algorithm from codes**: `normRankS` on the sizes
covered by the
code width, the given subroutines otherwise. -/
noncomputable def withNormRank (O : CanonOps F G D) (z σs : List Bool) (m n : ℕ) {e : ℕ}
    (C : Fin e → Matrix (Fin n) (Fin n) (SkewD (F.K z) (G z))) (B : NormRankOps (F.K z) (Fin e)) :
    NormRankOps (F.K z) (Fin e) :=
  { B with
    rk := fun h Y => if widthD (G z) (e * (m * h) + n * h) ≤ D z then
      normRankS O z σs e m n h (subCode F z e h Y) else rightRank (tensMat C Y) }

/-- A square over a division ring is invertible exactly when its rank is its size. -/
theorem rightRank_eq_iff_isUnit {E : Type*} [DivisionRing E] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) E) : rightRank M = s ↔ IsUnit M := by
  constructor
  · intro h
    have h2 := rightRank_add_rightNullity M
    have h0 : rightKer M = ⊥ := Submodule.finrank_eq_zero.mp (by
      change rightNullity M = 0
      rw [Fintype.card_fin] at h2
      omega)
    refine (SkewFields.isUnit_iff_mulVec_eq_zero M).mpr fun v hv => ?_
    have : v ∈ rightKer M := mem_rightKer.mpr hv
    rw [h0] at this
    exact (Submodule.mem_bot _).mp this
  · rintro ⟨⟨M, M', -, hM'⟩, rfl⟩
    have h0 : rightKer M = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      have hv' := congrArg (M' *ᵥ ·) (mem_rightKer.1 hv)
      simpa only [Matrix.mulVec_mulVec, hM', Matrix.one_mulVec, Matrix.mulVec_zero] using hv'
    have h2 := rightRank_add_rightNullity M
    have hn : rightNullity M = 0 := by
      change Module.finrank _ (rightKer M) = 0
      rw [h0, finrank_bot]
    rw [hn, Fintype.card_fin] at h2
    omega

/-- **The invertibility test on codes**: the rank of the output of a system with `s` inputs and
outputs is `s`. -/
def normInvS (O : CanonOps F G D) (z σ : List Bool) (m s : ℕ) : Bool :=
  decide (O.rankS z σ m s s = s)

end FPNormRank

end Counting
