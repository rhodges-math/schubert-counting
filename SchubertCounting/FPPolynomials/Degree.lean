module

public import SchubertCounting.FPPolynomials.CodesFP
public import SchubertCounting.FPLinearAlgebra.GaussJordanEchelon
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP

/-!
# Zero test, degree and leading coefficient on codes of polynomials

On the code of a polynomial `f` with `deg f < N`, `FPPolynomials.isZeroP` decides `f = 0`,
`FPPolynomials.topP` computes `natDeg f` (the last index with a nonzero code, found by a search
from the top) and `FPPolynomials.lcP` reads the code of the leading coefficient. All three are
polynomial-time.

## Main results

* `FPPolynomials.isZeroP_poly`, `FPPolynomials.topP_poly`, `FPPolynomials.lcP_poly`.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra Polynomial

variable (F : FieldCode)

/-- The zero test on `N` coefficients. -/
def isZeroP (z : List Bool) (N : ℕ) (x : List Bool) : Bool :=
  decide (∀ i < N, F.isZero z (F.blk z x i) = true)

/-- The degree on `N` coefficients: `N - 1 - j` for the first `j` such that coefficient
`N - 1 - j` is nonzero (`0` if there is none). -/
def topP (z : List Bool) (N : ℕ) (x : List Bool) : ℕ :=
  N - 1 - firstIdx (fun j => F.isZero z (F.blk z x (N - 1 - j)) = false) N

/-- The code of the leading coefficient. -/
def lcP (z : List Bool) (N : ℕ) (x : List Bool) : List Bool := F.blk z x (topP F z N x)

variable {F} {z : List Bool} {N : ℕ} {f : (F.K z)[X]}

/-- Reading a coefficient of the code of a polynomial. -/
theorem blk_polyEnc {i : ℕ} (hi : i < N) : F.blk z (polyEnc F z f N) i = F.enc z (f.coeff i) :=
  blk_vec _ hi

/-- **The zero test on codes.** -/
theorem isZeroP_poly (hf : f.degree < N) : isZeroP F z N (polyEnc F z f N) = decide (f = 0) := by
  unfold isZeroP
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h i hi => ?_⟩
  · ext i
    rw [coeff_zero]
    rcases Nat.lt_or_ge i N with hi | hi
    · have := h i hi
      rwa [blk_polyEnc hi, F.isZero_enc_iff] at this
    · exact (degree_lt_iff_coeff_zero f N).mp hf i hi
  · rw [blk_polyEnc hi, F.isZero_enc_iff, h, coeff_zero]

/-- **The degree on codes.** -/
theorem topP_poly (hf : f.degree < N) : topP F z N (polyEnc F z f N) = f.natDegree := by
  have hread : ∀ j < N, (F.isZero z (F.blk z (polyEnc F z f N) (N - 1 - j)) = false ↔
      f.coeff (N - 1 - j) ≠ 0) := fun j hj => by
    rw [blk_polyEnc (by omega), F.isZero_enc, decide_eq_false_iff_not]
  unfold topP
  rw [firstIdx_congr hread]
  by_cases h0 : f = 0
  · subst h0
    rw [firstIdx_eq_of le_rfl (fun k _ => by simp) (fun h => absurd h (lt_irrefl _)),
      natDegree_zero]
    omega
  · have hd : f.natDegree < N := (natDegree_lt_iff_degree_lt h0).mpr hf
    rw [firstIdx_eq_of (r := N - 1 - f.natDegree) (by omega) (fun k hk => ?_) (fun _ => ?_)]
    · omega
    · rw [not_not]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [show N - 1 - (N - 1 - f.natDegree) = f.natDegree by omega]
      exact leadingCoeff_ne_zero.mpr h0

/-- **The leading coefficient on codes.** -/
theorem lcP_poly (hN : 0 < N) (hf : f.degree < N) :
    lcP F z N (polyEnc F z f N) = F.enc z f.leadingCoeff := by
  rw [lcP, topP_poly hf]
  rcases eq_or_ne f 0 with h0 | h0
  · subst h0
    exact blk_polyEnc (by rw [natDegree_zero]; exact hN)
  · exact blk_polyEnc ((natDegree_lt_iff_degree_lt h0).mpr hf)

/-! ### Polynomial time -/

variable (F) {Z X : List Bool → List Bool} {Nn : List Bool → ℕ} (hZ : Z ∈ FP) (hN : UnaryFn Nn)
  (hX : X ∈ FP)
include hZ hN hX

/-- The zero test on codes is a polynomial-time predicate. -/
theorem isZeroP_pred : FPPred fun q => isZeroP F (Z q) (Nn q) (X q) = true := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  refine (fpPred_forall_bool (g := fun q i => F.isZero (Z q) (F.blk (Z q) (X q) i)) hN
    (F.isZero_FP hZ1 (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx))).of_iff
    fun q => ?_
  simp only [isZeroP, decide_eq_true_eq]

/-- The degree on codes is a polynomial-time number. -/
theorem topP_unary : UnaryFn fun q => topP F (Z q) (Nn q) (X q) := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hN1 := hN.comp pairFst_mem_FP
  have hf := UnaryFn.firstIdx_of_iff hN
    (p := fun q j => F.isZero (Z q) (F.blk (Z q) (X q) (Nn q - 1 - j)) = false)
    (r := fun y => F.isZero (Z (pairFst y))
      (F.blk (Z (pairFst y)) (X (pairFst y)) (Nn (pairFst y) - 1 - (pairSnd y).length)) = false)
    ((F.isZero_fpPred hZ1 (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX)
      ((hN1.sub (UnaryFn.const 1)).sub UnaryFn.idx))).not.of_iff fun y => by simp)
    fun q j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact (hN.sub (UnaryFn.const 1)).sub hf

/-- The leading coefficient on codes is polynomial-time. -/
theorem lcP_FP : (fun q => lcP F (Z q) (Nn q) (X q)) ∈ FP :=
  F.blk_FP hZ hX (topP_unary F hZ hN hX)

end FPPolynomials
