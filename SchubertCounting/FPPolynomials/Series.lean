module

public import SchubertCounting.FPPolynomials.CodesFP
public import SchubertCounting.FPLinearAlgebra.ExtCodeOverStr
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.Tactic.MoveAdd

/-!
# Truncated power series over a coded field

A power series `φ` over `F.K z` is written to order `N` by the codes of its first `N`
coefficients (`FPPolynomials.serEnc`). The inverse to order `N` (`FPPolynomials.invSerS`)
computes the coefficients one by one with the recursion
`(φ⁻¹)_k = -(φ_0)⁻¹ ∑_{i ≥ 1} φ_i (φ⁻¹)_{k-i}` of `PowerSeries.coeff_inv`; when `φ_0 ≠ 0`,
`φ⁻¹` is the inverse of `φ` (`PowerSeries.mul_inv_cancel`). Each step is polynomial-time.

## Main results

* `FPPolynomials.invEntS_enc`, `FPPolynomials.invStepS_enc`: the coefficients of the inverse on
  codes.
* `FPPolynomials.invEntS_FP`, `FPPolynomials.invStepS_FP`: they are polynomial-time.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra PowerSeries

variable (F : FieldCode)

/-- The code of a power series to order `N`: the codes of its first `N` coefficients. -/
noncomputable def serEnc (z : List Bool) (φ : PowerSeries (F.K z)) (N : ℕ) : List Bool :=
  F.vecEnc z (fun i => coeff i φ) N

/-- Coefficient `k` of the inverse, from the code `as` of the series and the code `g` of the
coefficients of the inverse below `k`. -/
def invEntS (z : List Bool) (as g : List Bool) (k : ℕ) : List Bool :=
  if k = 0 then F.inv z (F.blk z as 0)
  else F.negC z (F.mul z (F.inv z (F.blk z as 0)) (F.sumC z (fun i =>
    if k - i < k then F.mul z (F.blk z as i) (F.blk z g (k - i)) else F.zero z) (k + 1)))

/-- One step of the inversion: coefficient `k` is computed, the others are kept. -/
def invStepS (z : List Bool) (N : ℕ) (as : List Bool) (k : ℕ) (g : List Bool) : List Bool :=
  (List.range N).flatMap fun t => if t = k then fitTo (F.w z) (invEntS F z as g k)
    else F.blk z g t

/-- **The inverse to order `N` on codes**: `N` steps from the code of `0`. -/
def invSerS (z : List Bool) (N : ℕ) (as : List Bool) : List Bool :=
  loopN (fun k g => invStepS F z N as k g) N (F.xsZero z N)

variable {F} {z : List Bool} {N : ℕ}

/-- The coefficients of the inverse below `k`, and `0` from `k` on. -/
noncomputable def invPart (φ : PowerSeries (F.K z)) (k : ℕ) (t : ℕ) : F.K z :=
  if t < k then coeff t φ⁻¹ else 0

/-- **Coefficient `k` of the inverse on codes.** -/
theorem invEntS_enc (φ : PowerSeries (F.K z)) {k : ℕ} (hk : k < N) :
    invEntS F z (serEnc F z φ N) (F.vecEnc z (invPart φ k) N) k = F.enc z (coeff k φ⁻¹) := by
  have h0 : F.blk z (serEnc F z φ N) 0 = F.enc z (constantCoeff φ) := by
    rw [serEnc, blk_vec _ (by omega), coeff_zero_eq_constantCoeff_apply]
  have hs : F.sumC z (fun i => if k - i < k then F.mul z (F.blk z (serEnc F z φ N) i)
      (F.blk z (F.vecEnc z (invPart φ k) N) (k - i)) else F.zero z) (k + 1) =
      F.enc z (∑ i ∈ Finset.range (k + 1),
        if k - i < k then coeff i φ * coeff (k - i) φ⁻¹ else 0) :=
    F.sumC_enc z fun i hi => by
      split_ifs with hki
      · rw [serEnc, blk_vec _ (by omega), blk_vec _ (by omega), invPart, ite_eq_left hki,
          F.mul_enc]
      · exact F.zero_eq z
  unfold invEntS
  rw [h0, F.inv_enc, coeff_inv]
  split_ifs with hk0
  · rfl
  · rw [hs, F.mul_enc, F.negC_enc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, neg_mul]

/-- **One step of the inversion on codes.** -/
theorem invStepS_enc (φ : PowerSeries (F.K z)) {k : ℕ} (hk : k < N) :
    invStepS F z N (serEnc F z φ N) k (F.vecEnc z (invPart φ k) N) =
      F.vecEnc z (invPart φ (k + 1)) N := by
  refine flatMap_eq_vecEnc fun t ht => ?_
  by_cases htk : t = k
  · subst htk
    rw [ite_eq_left rfl, invEntS_enc φ hk, fitTo_of_length (F.length_enc _ _), invPart,
      ite_eq_left (Nat.lt_succ_self t)]
  · rw [ite_eq_right htk, blk_vec _ ht, invPart, invPart]
    congr 1
    exact if_congr (by omega) rfl rfl

/-! ### Polynomial time -/

variable (F) {Z AS : List Bool → List Bool} {Nn : List Bool → ℕ} (hZ : Z ∈ FP)
include hZ

/-- Coefficient `k` of the inverse on codes is polynomial-time. -/
theorem invEntS_FP {G : List Bool → List Bool} {Kk : List Bool → ℕ} (hA : AS ∈ FP) (hG : G ∈ FP)
    (hK : UnaryFn Kk) : (fun q => invEntS F (Z q) (AS q) (G q) (Kk q)) ∈ FP := by
  have hi0 := F.inv_FP hZ (F.blk_FP hZ hA (UnaryFn.const 0))
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hK1 := hK.comp pairFst_mem_FP
  have hterm : (fun y => if Kk (pairFst y) - (pairSnd y).length < Kk (pairFst y) then
      F.mul (Z (pairFst y)) (F.blk (Z (pairFst y)) (AS (pairFst y)) (pairSnd y).length)
        (F.blk (Z (pairFst y)) (G (pairFst y)) (Kk (pairFst y) - (pairSnd y).length))
      else F.zero (Z (pairFst y))) ∈ FP :=
    FPPred.ite_mem_FP (FPPred.lt (hK1.sub UnaryFn.idx) hK1)
      (F.mul_FP hZ1 (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hA) UnaryFn.idx)
        (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hG) (hK1.sub UnaryFn.idx))) (F.zero_FP' hZ1)
  have hsum := F.sumC_FP (g := fun q i => if Kk q - i < Kk q then
      F.mul (Z q) (F.blk (Z q) (AS q) i) (F.blk (Z q) (G q) (Kk q - i)) else F.zero (Z q))
    hZ (hK.add (UnaryFn.const 1)) hterm
  exact FPPred.ite_mem_FP (FPPred.eq hK (UnaryFn.const 0)) hi0
    (F.negC_FP hZ (F.mul_FP hZ hi0 hsum))

/-- One step of the inversion on codes is polynomial-time. -/
theorem invStepS_FP {G : List Bool → List Bool} {Kk : List Bool → ℕ} (hN : UnaryFn Nn)
    (hA : AS ∈ FP) (hK : UnaryFn Kk) (hG : G ∈ FP) :
    (fun q => invStepS F (Z q) (Nn q) (AS q) (Kk q) (G q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hG1 := mem_FP_comp pairFst_mem_FP hG
  exact flatMap_range_mem_FP' hN (FPPred.ite_mem_FP
    (FPPred.eq UnaryFn.idx (hK.comp pairFst_mem_FP))
    (fitTo_mem_FP (F.w_unary.comp hZ1) (invEntS_FP F hZ1 (mem_FP_comp pairFst_mem_FP hA) hG1
      (hK.comp pairFst_mem_FP)))
    (F.blk_FP hZ1 hG1 UnaryFn.idx))

end FPPolynomials
