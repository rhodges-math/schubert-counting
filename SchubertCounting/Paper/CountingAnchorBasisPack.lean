module

public import SchubertCounting.Paper.CountingAnchorBasisDigitsSpec
public import SchubertCounting.Paper.CountingAnchorPencilCostsSpec

/-!
# The packed values of a label for a given basis (Corollary 6.13)

With `D = δ c` and the digit bound `R = 2^B` of `CountingAnchorBasisDigits`, and for a degree
bound `m`, we read in polynomial time the packed values `λ(W_i)` of the rows `W_i` of
`Q_{ω,L}` and `λ(ω_e)` of the basis vectors, with the radix `β = 2T + 1`, `T = 2 m R`.

* `basisRadix`: `β`.
* `packedValue`, `packedCoord`: `λ(W_i)` and `λ(ω_e)`.
* `packedWidth`: a word width holding them.
* `packedValue_eq`, `packedCoord_eq`: the readings are the packings.
* `packedValue_fits`, `packedCoord_fits`: they fit the width.
* `intDigits_values_basis`, `intDigits_coord_basis`: the digits of `D W_i` and `D ω_e` lie in
  `[-R, R]`.
-/

@[expose] public section

namespace Counting.AnchorBasis

open Complexity LinearProgramming PrimeChart Finset BruhatIntervals.TypeA VectorValuation VecVer

/-- The digit bound `R = 2^B`. -/
noncomputable def basisBound (z : List Bool) : ℤ := 2 ^ digitWidth z

/-- **The radix** `β = 2T + 1` with `T = 2 m R`. -/
noncomputable def basisRadix (z : List Bool) (m : ℕ) : ℤ :=
  2 * (2 * (m : ℤ) * basisBound z) + 1

/-- **The packed value** `λ(W_i) = Σ_t D W_{i,t} β^{N-1-t}`. -/
noncomputable def packedValue (z : List Bool) (m i : ℕ) : ℤ :=
  ∑ t ∈ range (numCoord z), valueDigit z i t * basisRadix z m ^ (numCoord z - 1 - t)

/-- **The packed basis vector** `λ(ω_e) = Σ_t D ω_{e,t} β^{N-1-t}`. -/
noncomputable def packedCoord (z : List Bool) (m e : ℕ) : ℤ :=
  ∑ t ∈ range (numCoord z), coordDigit z e t * basisRadix z m ^ (numCoord z - 1 - t)

/-- A word width for the packed values. -/
noncomputable def packedWidth (z : List Bool) (m : ℕ) : ℕ :=
  numCoord z + digitWidth z + numCoord z * (digitWidth z + m + 3) + 2

/-- The radix is at least one. -/
theorem one_le_basisRadix (z : List Bool) (m : ℕ) : 1 ≤ basisRadix z m := by
  unfold basisRadix basisBound
  have : (0 : ℤ) ≤ 2 * (m : ℤ) * 2 ^ digitWidth z := by positivity
  omega

/-- The radix is at most `2^(B + m + 3)`. -/
theorem basisRadix_le (z : List Bool) (m : ℕ) :
    basisRadix z m ≤ 2 ^ (digitWidth z + m + 3) := by
  unfold basisRadix basisBound
  have hm : (m : ℤ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hp : (1 : ℤ) ≤ 2 ^ digitWidth z := one_le_pow₀ (by norm_num)
  calc 2 * (2 * (m : ℤ) * 2 ^ digitWidth z) + 1 ≤ 4 * ((m : ℤ) + 1) * 2 ^ digitWidth z := by
        nlinarith
    _ ≤ 4 * 2 ^ m * 2 ^ digitWidth z := by gcongr
    _ = 2 ^ (digitWidth z + m + 2) := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ (digitWidth z + m + 3) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The packed width holds the digit bound. -/
theorem digitWidth_le_packedWidth (z : List Bool) (m : ℕ) : digitWidth z ≤ packedWidth z m := by
  unfold packedWidth
  omega

/-! ### Polynomial time -/

variable {Z : List Bool → List Bool} {W M I : List Bool → ℕ}

/-- The packed width is a unary function. -/
theorem packedWidth_unary (hZ : Z ∈ FP) (hM : UnaryFn M) :
    UnaryFn fun q => packedWidth (Z q) (M q) := by
  have hN := numCoord_unary hZ
  have hB := digitWidth_unary hZ
  exact (((hN.add hB).add (hN.mul ((hB.add hM).add (UnaryFn.const 3)))).add (UnaryFn.const 2))

variable (hW : UnaryFn W) (hZ : Z ∈ FP) (hM : UnaryFn M) (hle : ∀ q, digitWidth (Z q) ≤ W q)
include hW hZ hM hle

omit hle in
/-- The radix `β` is a word. -/
theorem basisRadix_wordFn : WordFn W fun q => basisRadix (Z q) (M q) := by
  have h := ((WordFn.const hW 2).mul (((WordFn.const hW 2).mul (WordFn.ofNat hW hM)).mul_pow
    (digitWidth_unary hZ))).add (WordFn.const hW 1)
  exact h.of_eq fun q => by simp only [basisRadix, basisBound, mul_assoc]

/-- **The packed values `λ(W_i)` are computed in polynomial time.** -/
theorem packedValue_wordFn (hI : UnaryFn I) : WordFn W fun q => packedValue (Z q) (M q) (I q) := by
  have hN := numCoord_unary hZ
  have hP := (basisRadix_wordFn hW.lift (fst_comp hZ) hM.lift).pow
    ((hN.lift.sub (UnaryFn.const 1)).sub UnaryFn.index)
  have hD := valueDigit_wordFn hW.lift (fst_comp hZ) (fun q => hle (pairFst q)) hI.lift
    UnaryFn.index
  unfold packedValue
  exact WordFn.sum hW hN (hD.mul hP)

/-- **The packed basis vectors `λ(ω_e)` are computed in polynomial time.** -/
theorem packedCoord_wordFn (hI : UnaryFn I) : WordFn W fun q => packedCoord (Z q) (M q) (I q) := by
  have hN := numCoord_unary hZ
  have hP := (basisRadix_wordFn hW.lift (fst_comp hZ) hM.lift).pow
    ((hN.lift.sub (UnaryFn.const 1)).sub UnaryFn.index)
  have hD := coordDigit_wordFn hW.lift (fst_comp hZ) (fun q => hle (pairFst q)) hI.lift
    UnaryFn.index
  unfold packedCoord
  exact WordFn.sum hW hN (hD.mul hP)

omit hW hZ hM hle

/-! ### On the input of a label -/

/-- **The scale** `D = δ c` of the packing: the weight of the label times the common denominator
of the basis. -/
noncomputable def labelScale {n d : ℕ} (L : Label n d) (ω : LowerPos n → Fin (numLower n) → ℚ) :
    ℤ := (L.weight : ℤ) * basisDen ω

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (ω : LowerPos n → Fin (numLower n) → ℚ)

local notation "z₀" => pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω)
local notation "L" => Label.ofData j E
local notation "d" => numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
local notation "D" => labelScale (Label.ofData j E) ω

include hn hb hu hv hL

omit hn hb hu hv in
/-- The scale `D = δ c` is positive. -/
theorem scale_pos : (0 : ℤ) < D := by
  have hw : (0 : ℤ) < (L).weight := by
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hL.det_ne)
  exact mul_pos hw (basisDen_pos ω)

/-- **The packed value** of the `i`th parameter is `λ(W_i)`, `W = Q_{ω,L}`. -/
theorem packedValue_eq (m : ℕ) (i : Fin d) :
    (packedValue z₀ m i : ℚ) = pack (numLower n) D (basisRadix z₀ m) (toLex ((L).values ω i)) := by
  rw [labelScale, pack_eq_digitVal (γ := toLex ((L).values ω i)) (fun t => valueDigit z₀ i t)
      (fun t => (valueDigit_of u v w hn hb hu hv j E hL ω i t).symm),
    digitVal_ofFn, packedValue, numCoord_eq u v w hn j E ω, ← Fin.sum_univ_eq_sum_range]

/-- **The packed basis vector** at `e` is `λ(ω_e)`. -/
theorem packedCoord_eq (m : ℕ) (e : LowerPos n) :
    (packedCoord z₀ m (posIdx n e) : ℚ) =
      pack (numLower n) D (basisRadix z₀ m) (toLex (ω e)) := by
  rw [labelScale, pack_eq_digitVal (γ := toLex (ω e)) (fun t => coordDigit z₀ (posIdx n e) t)
      (fun t => (coordDigit_of u v w hn hb hu hv j E hL ω e t).symm),
    digitVal_ofFn, packedCoord, numCoord_eq u v w hn j E ω, ← Fin.sum_univ_eq_sum_range]

omit hb hu hv hL in
/-- The width bound used for the packed values. -/
private theorem packedWidth_bound (m : ℕ) {V : ℕ} (hV : packedWidth z₀ m ≤ V) :
    numLower n + (digitWidth z₀ + numLower n * (digitWidth z₀ + m + 3)) < V - 1 := by
  rw [packedWidth, numCoord_eq u v w hn j E ω] at hV
  omega

/-- The packed values fit the packed width. -/
theorem packedValue_fits (m : ℕ) {V : ℕ} (hV : packedWidth z₀ m ≤ V) (i : ℕ) :
    Fits V (packedValue z₀ m i) := by
  unfold packedValue
  rw [numCoord_eq u v w hn j E ω]
  exact AnchorPencil.fits_digitSum _ _ _ V _ (one_le_basisRadix z₀ m) (basisRadix_le z₀ m)
    (fun t ht => abs_valueDigit_le u v w hn hb hu hv j E hL ω i ⟨t, ht⟩)
    (packedWidth_bound u v w hn j E ω m hV)

omit hb hu hv hL in
/-- The packed basis vectors fit the packed width. -/
theorem packedCoord_fits (m : ℕ) {V : ℕ} (hV : packedWidth z₀ m ≤ V) (e : LowerPos n) :
    Fits V (packedCoord z₀ m (posIdx n e)) := by
  unfold packedCoord
  rw [numCoord_eq u v w hn j E ω]
  exact AnchorPencil.fits_digitSum _ _ _ V _ (one_le_basisRadix z₀ m) (basisRadix_le z₀ m)
    (fun t ht => abs_coordDigit_le u v w hn j E ω e ⟨t, ht⟩)
    (packedWidth_bound u v w hn j E ω m hV)

/-- The digits of `D W_i` lie in `[-R, R]`. -/
theorem intDigits_values_basis (i : Fin d) :
    IntDigits D (basisBound z₀) ((L).values ω i) := fun t =>
  ⟨valueDigit z₀ i t, (valueDigit_of u v w hn hb hu hv j E hL ω i t).symm,
    abs_valueDigit_le u v w hn hb hu hv j E hL ω i t⟩

/-- The digits of `D ω_e` lie in `[-R, R]`. -/
theorem intDigits_coord_basis (e : LowerPos n) : IntDigits D (basisBound z₀) (ω e) := fun t =>
  ⟨coordDigit z₀ (posIdx n e) t, (coordDigit_of u v w hn hb hu hv j E hL ω e t).symm,
    abs_coordDigit_le u v w hn j E ω e t⟩

end Counting.AnchorBasis
