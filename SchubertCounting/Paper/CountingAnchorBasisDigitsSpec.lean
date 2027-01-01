module

public import SchubertCounting.Paper.CountingAnchorBasisDigits

/-!
# The scaled values of a label for a given basis

On the input of a balanced triple, a label `L` and the code of a family `ω` of vectors of
`ℚ^N`, with `c = basisDen ω` the product of the denominators of the coordinates of `ω`,
`δ = |det 𝓔|` and `D = δ c`:

* `scaledCoord_of`: the coordinates of `c ω_e`;
* `valueDigit_of`, `coordDigit_of`: the digits read are those of `D W_i`, `W = Q_{ω,L}`, and of
  `D ω_e`;
* `abs_valueDigit_le`, `abs_coordDigit_le`: they lie in `[-2^B, 2^B]` for `B = digitWidth`.
-/

@[expose] public section

namespace Counting.AnchorBasis

open Complexity LinearProgramming PrimeChart Finset BruhatIntervals.TypeA

variable {n : ℕ}

/-- **The common denominator** of the coordinates of `ω`. -/
noncomputable def basisDen (ω : LowerPos n → Fin (numLower n) → ℚ) : ℤ :=
  ∏ k ∈ range (numLower n * numLower n), basisEntry ω (2 * k + 1)

/-- The coordinate `ω_{e,t}` times the common denominator: the numerator times the other
denominators. -/
noncomputable def basisNum (ω : LowerPos n → Fin (numLower n) → ℚ) (e : LowerPos n)
    (t : Fin (numLower n)) : ℤ :=
  (ω e t).num * ∏ k ∈ range (numLower n * numLower n),
    if k = basisIdx n e t then 1 else basisEntry ω (2 * k + 1)

/-- The denominators of the code are positive. -/
theorem basisEntry_den_pos (ω : LowerPos n → Fin (numLower n) → ℚ) {m : ℕ}
    (hk : m < numLower n * numLower n) : 0 < basisEntry ω (2 * m + 1) := by
  obtain ⟨e, t, rfl⟩ := exists_basisIdx hk
  rw [basisEntry_den]
  exact_mod_cast (ω e t).den_pos

/-- The common denominator is positive. -/
theorem basisDen_pos (ω : LowerPos n → Fin (numLower n) → ℚ) : 0 < basisDen ω :=
  prod_pos fun _ hk => basisEntry_den_pos ω (mem_range.1 hk)

/-- **`c ω_{e,t}`** is the numerator times the other denominators. -/
theorem basisNum_cast (ω : LowerPos n → Fin (numLower n) → ℚ) (e : LowerPos n)
    (t : Fin (numLower n)) : (basisNum ω e t : ℚ) = basisDen ω * ω e t := by
  have hi : basisIdx n e t ∈ range (numLower n * numLower n) := mem_range.2 (basisIdx_lt e t)
  have hprod : (∏ k ∈ range (numLower n * numLower n),
      if k = basisIdx n e t then (1 : ℤ) else basisEntry ω (2 * k + 1)) *
        basisEntry ω (2 * basisIdx n e t + 1) = basisDen ω := by
    rw [basisDen, ← prod_erase_mul _ _ hi,
      ← prod_erase_mul _ (fun k => basisEntry ω (2 * k + 1)) hi]
    simp only [↓reduceIte, mul_one]
    exact congrArg (· * _) (prod_congr rfl fun k hk => ite_eq_right_of_eq_false _ _
      (eq_false (ne_of_mem_erase hk)))
  rw [basisEntry_den] at hprod
  have hden : ((ω e t).den : ℚ) ≠ 0 := by exact_mod_cast (ω e t).den_nz
  rw [← hprod, basisNum]
  push_cast
  rw [← Rat.num_div_den (ω e t)]
  field_simp
  rw [Rat.num_div_den]
  ring

/-- A product of integers in `[-2^B, 2^B]` lies in `[-2^{Bm}, 2^{Bm}]`. -/
theorem abs_prod_range_le {B m : ℕ} (f : ℕ → ℤ) (hf : ∀ k < m, |f k| ≤ 2 ^ B) :
    |∏ k ∈ range m, f k| ≤ 2 ^ (B * m) := by
  rw [abs_prod]
  calc ∏ k ∈ range m, |f k| ≤ ∏ _k ∈ range m, (2 : ℤ) ^ B :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => hf k (mem_range.1 hk)
    _ = 2 ^ (B * m) := by rw [prod_const, card_range, ← pow_mul]

/-- A sum of `d` products `s_k (a_k - b_k)` with `|s_k| ≤ 2^S` and `|a_k|, |b_k| ≤ 2^C` lies in
`[-2^{d + S + 1 + C}, 2^{d + S + 1 + C}]`. -/
theorem abs_sum_mul_sub_le {d S C : ℕ} (s a b : Fin d → ℤ) (hs : ∀ k, |s k| ≤ 2 ^ S)
    (ha : ∀ k, |a k| ≤ 2 ^ C) (hb : ∀ k, |b k| ≤ 2 ^ C) :
    |∑ k, s k * (a k - b k)| ≤ 2 ^ (d + S + 1 + C) := by
  have hterm (k : Fin d) : |s k * (a k - b k)| ≤ 2 ^ S * (2 * 2 ^ C) := by
    rw [abs_mul]
    refine mul_le_mul (hs k) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    linarith [ha k, hb k]
  have hd : (d : ℤ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hterm k).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add, pow_add, pow_add, pow_one]
  have h0 : (0 : ℤ) ≤ 2 ^ S * (2 * 2 ^ C) := by positivity
  calc (d : ℤ) * (2 ^ S * (2 * 2 ^ C)) ≤ 2 ^ d * (2 ^ S * (2 * 2 ^ C)) :=
        mul_le_mul_of_nonneg_right hd h0
    _ = 2 ^ d * 2 ^ S * 2 * 2 ^ C := by ring

/-- The integers of the code lie in `[-2^B, 2^B]`. -/
theorem abs_basisEntry_le (ω : LowerPos n → Fin (numLower n) → ℚ) {k : ℕ}
    (hk : k < 2 * (numLower n * numLower n)) : |basisEntry ω k| ≤ 2 ^ basisWidth ω := by
  have h := fits_basisEntry ω hk
  unfold Fits at h
  exact h.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

/-- `c ω_{e,t}` lies in `[-2^{B(N² + 1)}, 2^{B(N² + 1)}]`. -/
theorem abs_basisNum_le (ω : LowerPos n → Fin (numLower n) → ℚ) (e : LowerPos n)
    (t : Fin (numLower n)) :
    |basisNum ω e t| ≤ 2 ^ (basisWidth ω * (numLower n * numLower n + 1)) := by
  have h1 : |(ω e t).num| ≤ 2 ^ basisWidth ω := by
    rw [← basisEntry_num]
    exact abs_basisEntry_le ω (by have := basisIdx_lt e t; omega)
  have h2 := abs_prod_range_le (B := basisWidth ω) (m := numLower n * numLower n)
    (fun k => if k = basisIdx n e t then (1 : ℤ) else basisEntry ω (2 * k + 1)) fun k hk => by
      split_ifs
      · simp only [abs_one]
        exact one_le_pow₀ (by norm_num)
      · exact abs_basisEntry_le ω (by omega)
  rw [basisNum, abs_mul, mul_add, mul_one, pow_add, mul_comm (2 ^ _)]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

variable (u v w : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
  (hb : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  (hu : (permutationCoxeterSystem n).BruhatLE u w)
  (hv : (permutationCoxeterSystem n).BruhatLE v w) (j : LowerPos n → LowerPos n)
  (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
    (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
  (hL : (Label.ofData j E).IsLabel (Fin.revPerm * w)) (ω : LowerPos n → Fin (numLower n) → ℚ)

local notation "z₀" => pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω)
local notation "Y" => primeIn u v w j E 0
local notation "L" => Label.ofData j E
local notation "d" => numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)

/-- The label input read from the code. -/
theorem labelIn_eq : labelIn z₀ = Y := by
  simp only [labelIn, AnchorPencil.primeOf, primeIn, pairFst_pair, List.replicate_zero]

/-- The basis code read from the input. -/
theorem basisIn_eq : basisIn z₀ = basisCode ω := pairSnd_pair _ _

/-- The width read from the basis code is its width. -/
theorem codeWidth_eq : codeWidth (basisIn z₀) = basisWidth ω := by
  rw [basisIn_eq u v w j E ω, codeWidth_basisCode]

include hn in
/-- The number of coordinates read is `N`. -/
theorem numCoord_eq : numCoord z₀ = numLower n := by
  rw [numCoord, labelIn_eq, nOf_of u v w (tripOf_primeIn u v w) (by omega)]

include hn in
/-- **The coordinates of `c ω_e` read from the code.** -/
theorem scaledCoord_of (e : LowerPos n) (t : Fin (numLower n)) :
    scaledCoord z₀ (posIdx n e) t = basisNum ω e t := by
  have hN := numCoord_eq u v w hn j E ω
  have hk : (posIdx n e : ℕ) * numLower n + t = basisIdx n e t := rfl
  have hc : ∀ k ∈ range (numLower n * numLower n),
      (if k = basisIdx n e t then (1 : ℤ) else codeEntry (basisCode ω) (2 * k + 1)) =
        if k = basisIdx n e t then 1 else basisEntry ω (2 * k + 1) := fun k hk' => by
    rw [codeEntry_basisCode ω (by have := mem_range.1 hk'; omega)]
  unfold scaledCoord
  rw [hN, basisIn_eq u v w j E ω, hk, codeEntry_basisCode ω (by have := basisIdx_lt e t; omega),
    basisEntry_num, basisNum, prod_congr rfl hc]

include hn hb hu hv hL

/-- The digits of `D W_i` as a sum over the nonanchor positions. -/
theorem valueDigit_eq (i t : ℕ) (ht : t < numLower n) :
    valueDigit z₀ i t = ∑ k : Fin d, scaledInvRead Y i k *
      (basisNum ω ((L).nonAnchorAt hL.card_nonAnchor k) ⟨t, ht⟩ -
        basisNum ω (j ((L).nonAnchorAt hL.card_nonAnchor k)) ⟨t, ht⟩) := by
  have hn0 : 0 < n := by omega
  have htrip : tripOf Y = tripleCode u v w := tripOf_primeIn u v w
  have hm := expMatRead_primeIn u v w hn hb hu hv j E hL 0
  obtain ⟨-, -, ha⟩ := rd_primeIn (p := 0) (j := j) (E := E) hn hb hu hv Y
  have hA : ∀ e < numLower n, ancOf Y e = anchorIdx (L).anchor e := ha
  unfold valueDigit
  rw [labelIn_eq, hm.1, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  let e := (L).nonAnchorAt hL.card_nonAnchor k
  have hPos : nonAnchorPos Y k = posIdx n e :=
    nonAnchorPos_of (nOf_of u v w htrip hn0) hA hL.card_nonAnchor k
  have hAnc : ancOf Y (posIdx n e) = posIdx n ((L).anchor e) :=
    (hA _ (posIdx n e).isLt).trans (anchorIdx_posIdx (L).anchor e)
  rw [hPos, hAnc, scaledCoord_of u v w hn j E ω e ⟨t, ht⟩,
    scaledCoord_of u v w hn j E ω ((L).anchor e) ⟨t, ht⟩]
  rfl

/-- **The digits of `D W_i`** read are those of `D Q_{ω,L}`, `D = δ c`. -/
theorem valueDigit_of (i : Fin d) (t : Fin (numLower n)) :
    (valueDigit z₀ i t : ℚ) = (((L).weight * basisDen ω : ℤ) : ℚ) * (L).values ω i t := by
  have hm := expMatRead_primeIn u v w hn hb hu hv j E hL 0
  have hI := weight_inv_of_matrix hm.1 hm.2 hL
  rw [valueDigit_eq u v w hn hb hu hv j E hL ω i t t.isLt]
  simp only [Label.values, hL.card_nonAnchor, dite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Label.anchorDiff, Pi.sub_apply]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [hI.2 i k, basisNum_cast, basisNum_cast]
  change _ = _ * (_ * (ω _ t - ω (j _) t))
  ring

/-- **The digits of `D ω_e`** read are those of `δ c ω_e`. -/
theorem coordDigit_of (e : LowerPos n) (t : Fin (numLower n)) :
    (coordDigit z₀ (posIdx n e) t : ℚ) = (((L).weight * basisDen ω : ℤ) : ℚ) * ω e t := by
  have hm := expMatRead_primeIn u v w hn hb hu hv j E hL 0
  have hI := weight_inv_of_matrix hm.1 hm.2 hL
  unfold coordDigit
  rw [scaledCoord_of u v w hn j E ω e t, labelIn_eq, hI.1]
  push_cast
  rw [basisNum_cast]
  ring

/-- The digits of `D W_i` lie in `[-2^B, 2^B]`. -/
theorem abs_valueDigit_le (i : ℕ) (t : Fin (numLower n)) :
    |valueDigit z₀ i t| ≤ 2 ^ digitWidth z₀ := by
  have hm := expMatRead_primeIn u v w hn hb hu hv j E hL 0
  have he : digitWidth z₀ =
      d + scaledInvWidth Y + 1 + basisWidth ω * (numLower n * numLower n + 1) := by
    rw [digitWidth, codeWidth_eq u v w j E ω, numCoord_eq u v w hn j E ω, labelIn_eq, hm.1]
  have hs (k : Fin d) : |scaledInvRead Y i k| ≤ 2 ^ scaledInvWidth Y :=
    (scaledInvRead_abs_le Y i k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h := abs_sum_mul_sub_le (S := scaledInvWidth Y)
    (C := basisWidth ω * (numLower n * numLower n + 1)) (fun k : Fin d => scaledInvRead Y i k)
    (fun k => basisNum ω ((L).nonAnchorAt hL.card_nonAnchor k) t)
    (fun k => basisNum ω (j ((L).nonAnchorAt hL.card_nonAnchor k)) t) hs
    (fun k => abs_basisNum_le ω _ _) (fun k => abs_basisNum_le ω _ _)
  rw [← he] at h
  rw [valueDigit_eq u v w hn hb hu hv j E hL ω i t t.isLt]
  exact h

omit hb hu hv hL in
/-- The digits of `D ω_e` lie in `[-2^B, 2^B]`. -/
theorem abs_coordDigit_le (e : LowerPos n) (t : Fin (numLower n)) :
    |coordDigit z₀ (posIdx n e) t| ≤ 2 ^ digitWidth z₀ := by
  have hw := weightRead_fits Y
  unfold Fits at hw
  have hw' : |weightRead Y| ≤ 2 ^ scaledInvWidth Y :=
    hw.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  unfold coordDigit
  rw [scaledCoord_of u v w hn j E ω e t, labelIn_eq, abs_mul]
  refine (mul_le_mul hw' (abs_basisNum_le ω e t) (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  rw [digitWidth, codeWidth_eq u v w j E ω, numCoord_eq u v w hn j E ω, labelIn_eq]
  omega

end Counting.AnchorBasis
