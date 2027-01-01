module

public import SchubertCounting.SkewFields.TightCoeff

/-! # The coefficients at a primary value as expressions in `T`

For a representation `R` with positive cycles, `M_ℓ M_{ℓ⁻¹} = 0` and nonnegative losses for a
potential `P`, let `Z` be its path sums and `T` those of its tight part (the tight inverse).

* `SkewFields.valPart_stackSeries_rec`: the part of `Zᵢⱼ` at loss `L`, from `Z = T + T X⁺ Z`.
* `SkewFields.valPart_stackSeries_eq`: it equals the expression `SkewFields.primaryAux` in the
  letters and the entries of `T`.
* `SkewFields.valPart_uZv_eq_primaryExpr`: the coefficient of `α Z β` at primary value `d` is
  `SkewFields.primaryExpr` evaluated at the letters and `T`.
-/

@[expose] public section

namespace SkewFields

open Matrix LinRep MNSeries

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι]
  {a : ι → ℤ} {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (a) in
/-- The letters `[ℓ]` of `k((F))`, the inverse letters included. -/
noncomputable def letterVal (ℓ : ι × Bool) : SeriesField k ι a := of (wordElt a [ℓ])

omit [Fintype ι] [DecidableEq ι] in
/-- The letter `[ℓ]` is homogeneous of value `ρ(ℓ)`. -/
theorem isHomog_letterVal (ℓ : ι × Bool) :
    IsHomog (rho a (FreeGroup.mk [ℓ])) (letterVal (k := k) a ℓ) := isHomog_of _

omit [DecidableEq ι] [DecidableEq σ] in
/-- The entries of `T X⁺ Z`, edge by edge. -/
theorem mul_letterMat_mul_apply (R' : LinRep k (ι × Bool) σ)
    (T Z : Matrix σ σ (SeriesField k ι a)) (i j : σ) :
    (T * R'.letterMat a * Z) i j = ∑ s, ∑ ℓ, ∑ t,
      T i s * letterVal a ℓ * algebraMap k _ (R'.trans ℓ s t) * Z t j := by
  simp only [Matrix.mul_apply, letterMat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [letterVal, mul_assoc]
  rfl

/-- `Z = T + T X⁺ Z`. -/
theorem stackSeries_eq_tight {R : LinRep k (ι × Bool) σ} (P : σ → ℤ) (hc : R.PositiveCycles a) :
    R.stackSeries hc = (tightRep a R P).stackSeries (positiveCycles_tightRep P hc) +
      (tightRep a R P).stackSeries (positiveCycles_tightRep P hc) *
        (looseRep a R P).letterMat a * R.stackSeries hc :=
  eq_add_mul_of_inv (by rw [← letterMat_tight_add_loose]; exact R.stackSeries_mul hc)
    ((tightRep a R P).stackSeries_mul _)

section Rec

variable {R : LinRep k (ι × Bool) σ} {P : σ → ℤ} (hP : LossNonneg a R P)
  (hc : R.PositiveCycles a) (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0)

include hP hMM in
/-- The part of `Zᵢⱼ` at loss `L`: `Tᵢⱼ` if `L = 0`, plus the loose edges `s → t` of loss
`0 < λ ≤ L` followed by the part of `Zₜⱼ` at loss `L - λ`. -/
theorem valPart_stackSeries_rec (L : ℕ) (i j : σ) :
    valPart a (P j - P i + L) (R.stackSeries hc i j) =
      (if L = 0 then (tightRep a R P).stackSeries (positiveCycles_tightRep P hc) i j else 0) +
      ∑ s, ∑ ℓ, ∑ t, if 0 < loss a P s ℓ t ∧ loss a P s ℓ t ≤ L then
        (tightRep a R P).stackSeries (positiveCycles_tightRep P hc) i s * letterVal a ℓ *
          algebraMap k _ (R.trans ℓ s t) *
          valPart a (P j - P t + (L - loss a P s ℓ t)) (R.stackSeries hc t j)
      else 0 := by
  set T := (tightRep a R P).stackSeries (positiveCycles_tightRep P hc)
  have hT := isHomog_tight_stackSeries (positiveCycles_tightRep P hc) (tightRep_mm hP hMM)
  conv_lhs => rw [stackSeries_eq_tight P hc]
  rw [Matrix.add_apply, map_add, mul_letterMat_mul_apply]
  congr 1
  · rw [valPart_of_isHomog (hT i j)]
    by_cases hL : L = 0
    · simp [hL]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hL]
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ℓ _ =>
      Finset.sum_congr rfl fun t _ => ?_
    have hH := ((hT i s).mul (isHomog_letterVal ℓ)).mul (isHomog_C (k := k) (a := a)
      ((looseRep a R P).trans ℓ s t))
    rw [show (algebraMap k (SeriesField k ι a)) ((looseRep a R P).trans ℓ s t) =
      C ((looseRep a R P).trans ℓ s t) from rfl, valPart_mul_left _ hH]
    by_cases hM : (looseRep a R P).trans ℓ s t = 0
    · rw [hM, map_zero, mul_zero, zero_mul]
      split_ifs with hcond
      · have : R.trans ℓ s t = 0 := by
          simpa [looseRep, show loss a P s ℓ t ≠ 0 by omega] using hM
        rw [this, map_zero, mul_zero, zero_mul]
      · rfl
    · have hl0 : loss a P s ℓ t ≠ 0 := fun h0 => hM (by simp [looseRep, h0])
      have hMp : (looseRep a R P).trans ℓ s t = R.trans ℓ s t := by simp [looseRep, hl0]
      have hpos : 0 < loss a P s ℓ t :=
        lt_of_le_of_ne (hP _ _ _ (hMp ▸ hM)) (Ne.symm hl0)
      have e : P j - P i + (L : ℤ) - (P s - P i + rho a (FreeGroup.mk [ℓ]) + 0) =
          P j - P t + (L - loss a P s ℓ t) := by unfold loss; ring
      rw [e, hMp]
      by_cases hle : loss a P s ℓ t ≤ L
      · rw [ite_eq_left ⟨hpos, hle⟩]; rfl
      · rw [ite_eq_right fun h => hle h.2, valPart_eq_zero_of_isAbove
          (isAbove_stackSeries hP hc hMM t j) (by omega), mul_zero]

include hP hMM in
/-- The part of `Zᵢⱼ` at loss `L` is the expression `Φ` in the letters and `T`. -/
theorem valPart_stackSeries_eq (n L : ℕ) (hL : L ≤ n) (i j : σ) :
    valPart a (P j - P i + L) (R.stackSeries hc i j) = primaryAux a R P (letterVal a)
      ((tightRep a R P).stackSeries (positiveCycles_tightRep P hc)) n L i j := by
  induction n generalizing L i j with
  | zero =>
    obtain rfl : L = 0 := by omega
    rw [valPart_stackSeries_rec hP hc hMM]
    have : ∀ s ℓ t, ¬(0 < loss a P s ℓ t ∧ loss a P s ℓ t ≤ ((0 : ℕ) : ℤ)) :=
      fun _ _ _ h => by omega
    rw [Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ =>
      Finset.sum_eq_zero fun t _ => ite_eq_right (this s ℓ t)]
    simp [primaryAux]
  | succ n ih =>
    rw [valPart_stackSeries_rec hP hc hMM]
    simp only [primaryAux, Matrix.add_apply, Matrix.of_apply]
    congr 1
    · split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ℓ _ =>
        Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, loss a P s ℓ t = m := ⟨_, (Int.toNat_of_nonneg h.1.le).symm⟩
        have hmL : m ≤ L := by rw [hm] at h; exact_mod_cast h.2
        have e : P j - P t + ((L : ℤ) - loss a P s ℓ t) = P j - P t + ((L - m : ℕ) : ℤ) := by
          rw [hm, Nat.cast_sub hmL]
        rw [e, ih (L - m) (by rw [hm] at h; have := h.1; omega) t j, hm, Int.toNat_natCast]
      · rfl

include hP hMM in
/-- **The coefficient at primary value `d`** of `α Z β` is the expression `Φ_d` evaluated at the
letters and at the tight path sums `T`. -/
theorem valPart_uZv_eq_primaryExpr (d : ℤ) :
    valPart a d (uZv R.start R.term (R.stackSeries hc)) = primaryExpr a R P (letterVal a)
      ((tightRep a R P).stackSeries (positiveCycles_tightRep P hc)) d := by
  simp only [uZv, Matrix.mul_apply, rowS, colS, Matrix.of_apply, map_sum]
  rw [primaryExpr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valPart_mul_right _ _ (isHomog_C _), sub_zero, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valPart_mul_left _ (isHomog_C _), sub_zero]
  by_cases hd : P j - P i ≤ d
  · rw [ite_eq_left hd]
    have e : d = P j - P i + ((d - (P j - P i)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    conv_lhs => rw [e]
    rw [valPart_stackSeries_eq hP hc hMM _ _ le_rfl]
    rfl
  · rw [ite_eq_right hd, valPart_eq_zero_of_isAbove (isAbove_stackSeries hP hc hMM i j)
      (by omega), mul_zero, zero_mul]

end Rec

end SkewFields
