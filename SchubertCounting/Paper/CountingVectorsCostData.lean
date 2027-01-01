module

public import SchubertCounting.Paper.CountingVectorsRadix
public import SchubertCounting.Paper.CountingWeights
public import SchubertCounting.Paper.CountingLabel
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The common costs and their digits

With `N = n(n + 1)/2` and the radix `R = (2N + 1)^{2N + 4}` (`vecRadix`):
* `commonCost n e`: the integer `Ω_e` read from the digits of `ω_e` (6.18);
* `commonValues L`: the column `W*`, the reading of the values `W_i` (2.37); it solves
  `α_e W* = Ω_e - Ω_{j(e)}` (`commonValues_row`);
* with `δ = |det 𝓔|`, `δ W` has integer digits of absolute value at most `C = 2 N^{2N+1}`
  (`intDigits_values`): Cramer's rule, `δ 𝓔⁻¹ = ± adj 𝓔`, and the determinant expansion of the
  minors of `𝓔` (entries in `[-N, N]`), `d! N^d ≤ N^{2N}`;
* digit bounds for the values of monomials and of indicator rows (`intDigits_rowVal`,
  `intDigits_chi`), and `2 (N^2 + N + 4) C < R` (`two_diffBound_lt`).
-/

@[expose] public section

namespace Counting

open Matrix

/-- **The radix** `R = (2N + 1)^{2N + 4}` of the common costs. -/
def vecRadix (n : ℕ) : ℤ := (2 * numLower n + 1) ^ (2 * numLower n + 4)

/-- The digit bound `C = 2 N^{2N+1}` of `δ W`. -/
def digitBound (n : ℕ) : ℤ := 2 * (numLower n : ℤ) ^ (2 * numLower n + 1)

/-- The digit bound `(N^2 + N + 4) C` of the differences compared on the generating points. -/
def diffBound (n : ℕ) : ℤ := ((numLower n : ℤ) ^ 2 + numLower n + 4) * digitBound n

variable {n : ℕ}

/-- `N ≥ 1` for `n ≥ 1`. -/
theorem one_le_numLower (hn : 0 < n) : 1 ≤ numLower n :=
  Fintype.card_pos_iff.2 ⟨LowerPos.mk ⟨0, hn⟩ ⟨0, hn⟩ le_rfl⟩

/-- `C ≥ 0`. -/
theorem digitBound_nonneg : 0 ≤ digitBound n := by unfold digitBound; positivity

/-- `(N^2 + N + 4) C ≥ 0`. -/
theorem diffBound_nonneg : 0 ≤ diffBound n := by
  unfold diffBound; exact mul_nonneg (by positivity) digitBound_nonneg

/-- **The radix is large enough**: `2 (N^2 + N + 4) C < R`. -/
theorem two_diffBound_lt (hn : 0 < n) : 2 * diffBound n < vecRadix n := by
  have hN : (1 : ℤ) ≤ numLower n := by exact_mod_cast one_le_numLower hn
  set N : ℤ := (numLower n : ℤ) with hNdef
  have h1 : N ^ (2 * numLower n + 1) ≤ (2 * N + 1) ^ (2 * numLower n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : 0 < N ^ (2 * numLower n + 1) := by positivity
  have h3 : 4 * (N ^ 2 + N + 4) < (2 * N + 1) ^ 3 := by nlinarith
  have e : vecRadix n = (2 * N + 1) ^ 3 * (2 * N + 1) ^ (2 * numLower n + 1) := by
    rw [vecRadix, ← pow_add]; congr 1; ring
  rw [e, diffBound, digitBound]
  calc 2 * ((N ^ 2 + N + 4) * (2 * N ^ (2 * numLower n + 1)))
      = 4 * (N ^ 2 + N + 4) * N ^ (2 * numLower n + 1) := by ring
    _ < (2 * N + 1) ^ 3 * N ^ (2 * numLower n + 1) := mul_lt_mul_of_pos_right h3 h2
    _ ≤ (2 * N + 1) ^ 3 * (2 * N + 1) ^ (2 * numLower n + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **`Ω_e`**: the digits of `ω_e` (6.18) read in the radix `R`. -/
noncomputable def commonCost (n : ℕ) (e : LowerPos n) : ℚ :=
  radixRead (vecRadix n) (stdWeight e)

variable {d b : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}

/-- **`W*`**: the values `W_i` of (2.37) at the weights (6.18), read in the radix `R`. -/
noncomputable def commonValues (L : Label n d) (i : Fin d) : ℚ :=
  radixRead (vecRadix n) (L.values stdWeight i)

/-- The reading of the value of a Laurent monomial. -/
theorem radixRead_rowVal (R : ℤ) (W : Fin d → Fin b → ℚ) (α : Fin d → ℤ) :
    radixRead R (rowVal W α) = ∑ i, (α i : ℚ) * radixRead R (W i) := by
  simp [rowVal, map_sum, map_smul]

/-- The column `W*` satisfies `α_e W* = Ω_e - Ω_{j(e)}` for `e ∉ J`. -/
theorem commonValues_row (hL : L.IsLabel z) {e : LowerPos n} (he : L.anchor e ≠ e) :
    ∑ i, (L.row e i : ℚ) * commonValues L i = commonCost n e - commonCost n (L.anchor e) := by
  simp only [commonValues, commonCost]
  rw [← radixRead_rowVal, Label.rowVal_values hL stdWeight he, map_sub]

/-- Digits of `δ v` from integer digits of `δ • v`. -/
theorem IntDigits.of_smul {δ D : ℤ} {v : Fin b → ℚ} (h : IntDigits 1 D ((δ : ℚ) • v)) :
    IntDigits δ D v := fun t => by
  obtain ⟨c, hc, hcD⟩ := h t
  exact ⟨c, by simpa using hc, hcD⟩

/-- With integer digits, `δ` times the reading is an integer. -/
theorem IntDigits.exists_int {δ D : ℤ} {v : Fin b → ℚ} (h : IntDigits δ D v) (R : ℤ) :
    ∃ k : ℤ, (δ : ℚ) * radixRead R v = k := by
  choose c hc _ using h
  have hv : (δ : ℚ) • v = castVec c := funext fun t => by simp [castVec, hc t]
  exact ⟨digitVal R (List.ofFn c), by rw [← smul_eq_mul, ← map_smul, hv, radixRead_digits]⟩

/-- For `δ ≥ 1` the coordinates themselves are bounded by `D`. -/
theorem IntDigits.abs_le {δ D : ℤ} {v : Fin b → ℚ} (hδ : 1 ≤ δ) (h : IntDigits δ D v)
    (t : Fin b) : |v t| ≤ D := by
  obtain ⟨c, hc, hcD⟩ := h t
  have hδ' : (1 : ℚ) ≤ δ := by exact_mod_cast hδ
  calc |v t| ≤ |(δ : ℚ) * v t| := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℚ) < δ)]
        exact le_mul_of_one_le_left (abs_nonneg _) hδ'
    _ = |(c : ℚ)| := by rw [hc]
    _ ≤ D := by exact_mod_cast hcD

/-- The digits of `ω_e` (6.18) are `0` or `1`. -/
theorem intDigits_stdWeight {δ : ℤ} (hδ : 0 ≤ δ) (e : LowerPos n) :
    IntDigits δ δ (stdWeight e) := fun t => by
  unfold stdWeight colInd
  split_ifs
  · exact ⟨δ, by simp, by rw [abs_of_nonneg hδ]⟩
  · exact ⟨0, by simp, by simpa using hδ⟩

/-- **Cramer's rule**: `det 𝓔 · W_i = ∑_k adj(𝓔)_{ik} (ω_{e_k} - ω_{j(e_k)})`. -/
theorem det_smul_values (hL : L.IsLabel z) (ω : LowerPos n → Fin b → ℚ) (i : Fin d) :
    ((L.exponentMatrix.det : ℤ) : ℚ) • L.values ω i =
      ∑ k, ((L.exponentMatrix.adjugate i k : ℤ) : ℚ) • L.anchorDiff ω hL.card_nonAnchor k := by
  simp only [Label.values, hL.card_nonAnchor, ↓reduceDIte]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  have hdet : (L.exponentMatrix.map (Int.cast : ℤ → ℚ)).det = (L.exponentMatrix.det : ℚ) :=
    (Int.cast_det _).symm
  have hadj : (L.exponentMatrix.map (Int.cast : ℤ → ℚ)).adjugate i k =
      (L.exponentMatrix.adjugate i k : ℚ) := by
    have := congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate L.exponentMatrix) i) k
    simpa using this.symm
  have hne : (L.exponentMatrix.det : ℚ) ≠ 0 := by exact_mod_cast hL.det_ne
  rw [Matrix.inv_def, Matrix.smul_apply, hdet, hadj, Ring.inverse_eq_inv', smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- There are at most `N` allowed positions. -/
theorem card_allowedPos_le (z : Equiv.Perm (Fin n)) : Fintype.card (AllowedPos z) ≤ numLower n :=
  Fintype.card_le_of_injective (fun f : AllowedPos z => f.1) Subtype.val_injective

/-- `ℓ(w) ≤ N`. -/
theorem le_numLower (hL : L.IsLabel z) : d ≤ numLower n := by
  rw [← hL.card_nonAnchor]
  exact Fintype.card_le_of_injective (fun e : L.NonAnchor => e.1) Subtype.val_injective

/-- The entries of `𝓔` lie in `[-N, N]`. -/
theorem abs_exponentMatrix_le_numLower (hL : L.IsLabel z) (k i : Fin d) :
    |L.exponentMatrix k i| ≤ numLower n := by
  rw [Label.exponentMatrix_apply hL]
  exact (hL.row_bound _ _).trans (by exact_mod_cast card_allowedPos_le z)

/-- `d! N^d ≤ N^{2N}`. -/
theorem factorial_mul_pow_le (hL : L.IsLabel z) (hn : 0 < n) :
    ((d.factorial : ℕ) : ℤ) * (numLower n : ℤ) ^ d ≤ (numLower n : ℤ) ^ (2 * numLower n) := by
  have hd := le_numLower hL
  have hN := one_le_numLower hn
  have h : d.factorial * numLower n ^ d ≤ numLower n ^ (2 * numLower n) := by
    calc d.factorial * numLower n ^ d ≤ numLower n ^ numLower n * numLower n ^ numLower n :=
          Nat.mul_le_mul ((Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left hd d).trans
            (Nat.pow_le_pow_right hN hd))) (Nat.pow_le_pow_right hN hd)
      _ = numLower n ^ (2 * numLower n) := by rw [← pow_add]; congr 1; ring
  exact_mod_cast h

/-- The minors of `𝓔`: `|adj(𝓔)_{ik}| ≤ d! N^d`. -/
theorem abs_adjugate_le (hL : L.IsLabel z) (hn : 0 < n) (i k : Fin d) :
    |L.exponentMatrix.adjugate i k| ≤ ((d.factorial : ℕ) : ℤ) * (numLower n : ℤ) ^ d := by
  rw [adjugate_apply]
  have hN : (1 : ℤ) ≤ numLower n := by exact_mod_cast one_le_numLower hn
  have := Matrix.det_le (abv := AbsoluteValue.abs) (x := (numLower n : ℤ))
    (A := L.exponentMatrix.updateRow k (Pi.single i 1)) fun r c => by
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp [hN, le_trans zero_le_one hN]
      · exact abs_exponentMatrix_le_numLower hL r c
  simpa using this

/-- **The digits of `δ W`**: `δ W_i` has integer digits of absolute value at most `C`. -/
theorem intDigits_values (hL : L.IsLabel z) (hn : 0 < n) (i : Fin d) :
    IntDigits (L.weight : ℤ) (digitBound n) (L.values stdWeight i) := by
  apply IntDigits.of_smul
  have hdiff : ∀ k, IntDigits 1 2 (L.anchorDiff stdWeight hL.card_nonAnchor k) := fun k =>
    (intDigits_stdWeight zero_le_one _).sub (intDigits_stdWeight zero_le_one _)
  have hsum := intDigits_sum Finset.univ _ (fun k => |L.exponentMatrix.adjugate i k| * 2)
    fun k _ => (hdiff k).zsmul (L.exponentMatrix.adjugate i k)
  rw [← det_smul_values hL] at hsum
  have hw : ((L.weight : ℤ) : ℚ) = ((L.exponentMatrix.det : ℤ) : ℚ) ∨
      ((L.weight : ℤ) : ℚ) = -((L.exponentMatrix.det : ℤ) : ℚ) := by
    simp only [Label.weight, Int.natCast_natAbs]
    rcases abs_choice L.exponentMatrix.det with h | h <;> rw [h] <;> simp
  have hb : ∑ k, |L.exponentMatrix.adjugate i k| * 2 ≤ digitBound n := by
    have hd : (d : ℤ) ≤ numLower n := by exact_mod_cast le_numLower hL
    calc ∑ k, |L.exponentMatrix.adjugate i k| * 2
        ≤ ∑ _k : Fin d, ((d.factorial : ℕ) : ℤ) * (numLower n : ℤ) ^ d * 2 :=
          Finset.sum_le_sum fun k _ => by linarith [abs_adjugate_le hL hn i k]
      _ = d * (((d.factorial : ℕ) : ℤ) * (numLower n : ℤ) ^ d) * 2 := by simp; ring
      _ ≤ numLower n * (numLower n : ℤ) ^ (2 * numLower n) * 2 := by
          gcongr
          exact factorial_mul_pow_le hL hn
      _ = digitBound n := by rw [digitBound, pow_succ]; ring
  rcases hw with h | h
  · rw [h]; exact hsum.mono hb
  · rw [h, neg_smul]; exact hsum.neg.mono hb

/-- `δ ≥ 1`. -/
theorem one_le_weight (hL : L.IsLabel z) : (1 : ℤ) ≤ L.weight := by
  have := Int.natAbs_pos.2 hL.det_ne
  exact_mod_cast this

/-- `δ ≤ C`. -/
theorem weight_le_digitBound (hL : L.IsLabel z) (hn : 0 < n) : (L.weight : ℤ) ≤ digitBound n := by
  have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (x := (numLower n : ℤ))
    (A := L.exponentMatrix) fun r c => abs_exponentMatrix_le_numLower hL r c
  have h2 : (L.weight : ℤ) = |L.exponentMatrix.det| := by simp [Label.weight]
  have hN : (1 : ℤ) ≤ numLower n := by exact_mod_cast one_le_numLower hn
  rw [h2, digitBound, pow_succ]
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h1
  have h3 := factorial_mul_pow_le hL hn
  have h4 : (0 : ℤ) ≤ (numLower n : ℤ) ^ (2 * numLower n) := by positivity
  nlinarith

/-- **The values of monomials**: for `|α_i| ≤ M`, `δ (α W)` has digits at most `ℓ(w) M C`. -/
theorem intDigits_rowVal (hL : L.IsLabel z) (hn : 0 < n) {M : ℤ} (α : Fin d → ℤ)
    (hα : ∀ i, |α i| ≤ M) :
    IntDigits (L.weight : ℤ) (d * M * digitBound n) (rowVal (L.values stdWeight) α) := by
  have := intDigits_sum Finset.univ _ (fun i => |α i| * digitBound n)
    fun i _ => (intDigits_values hL hn i).zsmul (α i)
  refine this.mono ?_
  calc ∑ i, |α i| * digitBound n ≤ ∑ _i : Fin d, M * digitBound n :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hα i) digitBound_nonneg
    _ = d * M * digitBound n := by simp; ring

/-- **The values of indicator rows**: for `|χ_e| ≤ 1`, `δ (χ ω)` has digits at most `N C`. -/
theorem intDigits_chi (hL : L.IsLabel z) (hn : 0 < n) (χ : LowerPos n → ℤ)
    (hχ : ∀ e, |χ e| ≤ 1) :
    IntDigits (L.weight : ℤ) (numLower n * digitBound n) (∑ e, (χ e : ℚ) • stdWeight e) := by
  have hδ : (0 : ℤ) ≤ L.weight := by positivity
  have := intDigits_sum Finset.univ _ (fun e => |χ e| * L.weight)
    fun e _ => (intDigits_stdWeight hδ e).zsmul (χ e)
  refine this.mono ?_
  calc ∑ e, |χ e| * (L.weight : ℤ) ≤ ∑ _e : LowerPos n, digitBound n :=
        Finset.sum_le_sum fun e _ => by
          have := weight_le_digitBound hL hn
          nlinarith [hχ e, abs_nonneg (χ e)]
    _ = numLower n * digitBound n := by simp [numLower]

end Counting
