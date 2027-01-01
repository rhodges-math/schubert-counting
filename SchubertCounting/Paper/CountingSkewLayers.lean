module

public import SchubertCounting.Paper.CountingSkewSystems
public import SchubertCounting.Paper.CountingSkewTight
public import SchubertCounting.SkewFields.LayersValue

/-!
# Consecutive primary coefficients

Let `f ≠ 0` have full canonical form `(p, α, M, β)` at costs `a`, put `P i = ρ(pᵢ)` and let
`m = ρ(p_{j₀})` be its least primary value. The losses are those of the full canonical
form: a transition `i → j` with label `ℓ` has loss `P i + ρ(ℓ) - P j ≥ 0`, a start at `i` has loss
`-P i ≥ 0`, and an end at `j` has the additional loss `P j - m ≥ 0`.

The leveled system (`layerSys`) has the states `(i, s)` at levels `s = 0, …, L`: a start at `i`
on the level of its start loss, a transition of loss `e` from level `s` to level `s + e` with the
original coefficient times its signed letter (`levTrans`), and a terminal contribution of end
loss `e` from level `s` to output `s + e`. Its square `I - ∑_ℓ M^lev_ℓ [ℓ]` is block upper
triangular in the levels with diagonal blocks `I - ∑_ℓ M⁰_ℓ [ℓ]`, whose inverse has entries in `𝔻`.

* `layers`: the square is invertible over `k((F))`, the output `d` of the
  system is the coefficient of `f` at primary value `m + d` for `d = 0, …, L`, and the square has
  the stated block structure and dimension `n (L + 1)`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix MNSeries

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {n : ℕ}

variable (a : ι → ℤ) (p : Fin n → List (ι × Bool)) (α β : Fin n → k)
  (M : ι × Bool → Matrix (Fin n) (Fin n) k)

/-- The leveled transitions: a transition `i → j` of loss `e` from level `s` to level `s + e`. -/
def levTrans (L : ℕ) (ℓ : ι × Bool) : Matrix (Fin n × Fin (L + 1)) (Fin n × Fin (L + 1)) k :=
  fun x y => if loss a (wordPot a p) x.1 ℓ y.1 = ((y.2 : ℕ) : ℤ) - ((x.2 : ℕ) : ℤ)
    then M ℓ x.1 y.1 else 0

/-- The leveled system for the least value `m` and levels `0, …, L`: the square
`I - ∑_ℓ M^lev_ℓ [ℓ]`, the start row on the level of the start loss `-P i`, and the terminal
column for output `d` from the level `d - (P j - m)`. -/
def layerSys (m : ℤ) (L : ℕ) : LinSystem k ι (Fin n × Fin (L + 1)) (Fin (L + 1)) Unit where
  Q₀ := 1
  Qℓ ℓ := -levTrans a p M L ℓ
  B x d := if ((d : ℕ) : ℤ) = ((x.2 : ℕ) : ℤ) + (wordPot a p x.1 - m) then β x.1 else 0
  C _ x := if ((x.2 : ℕ) : ℤ) = -wordPot a p x.1 then α x.1 else 0

omit [DecidableEq k] [DecidableEq ι] in
/-- The leveled square is the leveled matrix of `I - ∑_ℓ M_ℓ [ℓ]`. -/
theorem layerSys_square (m : ℤ) (L : ℕ) :
    (layerSys a p α β M m L).square a =
      lev (wordPot a p) L (1 - (LinRep.ofData α M β).letterMat a) := by
  rw [lev_sub, lev_one]
  refine Matrix.ext fun ⟨i, s⟩ ⟨j, t⟩ => ?_
  simp only [LinSystem.square, affMat, affSeries, layerSys, lev, LinRep.letterMat,
    Matrix.sub_apply, map_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hh : IsHomog (rho a (FreeGroup.mk [ℓ]) + 0)
        ((MNSeries.of (wordElt a [ℓ]) : SeriesField k ι a) * MNSeries.C (M ℓ i j)) :=
      (isHomog_letterVal (k := k) (a := a) ℓ).mul (isHomog_C _)
    change _ = -valPart a _ ((MNSeries.of (wordElt a [ℓ]) : SeriesField k ι a) *
      MNSeries.C (M ℓ i j))
    rw [valPart_of_isHomog hh]
    simp only [levTrans, Matrix.neg_apply]
    by_cases h : loss a (wordPot a p) i ℓ j = ((t : ℕ) : ℤ) - ((s : ℕ) : ℤ)
    · have h' : rho a (FreeGroup.mk [ℓ]) + 0 =
          wordPot a p j - wordPot a p i + ((t : ℕ) : ℤ) - ((s : ℕ) : ℤ) := by
        unfold loss at h; omega
      simp only [h, h', ↓reduceIte, map_neg, neg_mul]
      exact congrArg Neg.neg (C_mul_comm (M ℓ i j) _)
    · have h' : ¬ rho a (FreeGroup.mk [ℓ]) =
          wordPot a p j - wordPot a p i + ((t : ℕ) : ℤ) - ((s : ℕ) : ℤ) := by
        unfold loss at h; omega
      simp [h, h']

omit [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- The leveled transitions vanish from a level to a lower one. -/
theorem levTrans_lower (hP : LossNonneg a (LinRep.ofData α M β) (wordPot a p)) (L : ℕ)
    (ℓ : ι × Bool) (x y : Fin n × Fin (L + 1)) (hxy : y.2 < x.2) : levTrans a p M L ℓ x y = 0 := by
  unfold levTrans
  refine ite_eq_right_iff.2 fun hc => ?_
  by_contra hm
  have := hP ℓ x.1 y.1 hm
  rw [Fin.lt_def] at hxy
  omega

omit [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- On each level the leveled transitions are the tight transitions `M⁰_ℓ`. -/
theorem levTrans_diag (L : ℕ) (ℓ : ι × Bool) (i j : Fin n) (s : Fin (L + 1)) :
    levTrans a p M L ℓ (i, s) (j, s) =
      (tightRep a (LinRep.ofData α M β) (wordPot a p)).trans ℓ i j := by
  simp [levTrans, tightRep, LinRep.ofData]

omit [DecidableEq k] [Fintype ι] [DecidableEq ι] in
/-- The output at level `d` of one pair of states: only the start level `cs` and the level
`d - ce` of the end contribute. -/
theorem sum_levels {L : ℕ} (d : Fin (L + 1)) (u v : k) (cs ce c₀ : ℤ) (z : SeriesField k ι a)
    (hz : IsAbove c₀ z) (hcs : u ≠ 0 → 0 ≤ cs) (hce : v ≠ 0 → 0 ≤ ce) :
    ∑ t : Fin (L + 1), ∑ s : Fin (L + 1),
      algebraMap k (SeriesField k ι a) (if ((s : ℕ) : ℤ) = cs then u else 0) *
        valPart a (c₀ + ((t : ℕ) : ℤ) - ((s : ℕ) : ℤ)) z *
        algebraMap k (SeriesField k ι a) (if ((d : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ce then v else 0) =
      C u * valPart a (c₀ + ((d : ℕ) : ℤ) - ce - cs) z * C v := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨S, rfl⟩ := Int.eq_ofNat_of_zero_le (hcs hu)
  obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le (hce hv)
  have hd := d.2
  by_cases hin : S ≤ L ∧ E ≤ (d : ℕ)
  · set s₀ : Fin (L + 1) := ⟨S, by omega⟩
    set t₀ : Fin (L + 1) := ⟨(d : ℕ) - E, by omega⟩
    rw [Finset.sum_eq_single t₀, Finset.sum_eq_single s₀]
    · have e1 : ((s₀ : ℕ) : ℤ) = (S : ℤ) := rfl
      have e2 : ((d : ℕ) : ℤ) = ((t₀ : ℕ) : ℤ) + (E : ℤ) := by simp [t₀]; omega
      have e3 : c₀ + ((t₀ : ℕ) : ℤ) - ((s₀ : ℕ) : ℤ) = c₀ + ((d : ℕ) : ℤ) - E - S := by
        simp [t₀, s₀]; omega
      have c1 : (if ((s₀ : ℕ) : ℤ) = (S : ℤ) then u else 0) = u :=
        ite_eq_left_iff.2 fun h => absurd e1 h
      have c2 : (if ((d : ℕ) : ℤ) = ((t₀ : ℕ) : ℤ) + (E : ℤ) then v else 0) = v :=
        ite_eq_left_iff.2 fun h => absurd e2 h
      rw [c1, c2, e3]
      rfl
    · intro s _ hs
      have : ¬ ((s : ℕ) : ℤ) = (S : ℤ) := fun h => hs (Fin.ext (by simp [s₀]; omega))
      simp [this]
    · simp
    · intro t _ ht
      have : ¬ ((d : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (E : ℤ) := fun h =>
        ht (Fin.ext (by simp [t₀]; omega))
      simp [this]
    · simp
  · rw [valPart_eq_zero_of_isAbove hz (by omega), mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun s _ => ?_
    have hs := s.2
    have ht := t.2
    by_cases h1 : ((s : ℕ) : ℤ) = (S : ℤ)
    · have h2 : ¬ ((d : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (E : ℤ) := fun h2 => hin ⟨by omega, by omega⟩
      simp [h2]
    · simp [h1]

omit [DecidableEq k] [DecidableEq ι] in
/-- The outputs of the leveled system, with the inverse the leveled path sums `Z`, are the
coefficients of `α Z β` at the values `m, …, m + L`. -/
theorem layerSys_out {Z : Matrix (Fin n) (Fin n) (SeriesField k ι a)} {m : ℤ} {L : ℕ}
    (hZ : Above (wordPot a p) Z) (hst : ∀ i, α i ≠ 0 → wordPot a p i ≤ 0)
    (hend : ∀ j, β j ≠ 0 → m ≤ wordPot a p j) (d : Fin (L + 1)) :
    ((layerSys a p α β M m L).outMat a * lev (wordPot a p) L Z *
      (layerSys a p α β M m L).inMat a) () d = valPart a (m + d) (LinRep.uZv α β Z) := by
  simp only [LinRep.uZv, Matrix.mul_apply, LinRep.rowS, LinRep.colS, Matrix.of_apply,
    Finset.sum_mul, map_sum, LinSystem.outMat, LinSystem.inMat, Matrix.map_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valPart_mul_right _ _ (isHomog_C _), sub_zero, valPart_mul_left _ (isHomog_C _), sub_zero]
  have e := sum_levels a d (α i) (β j) (-wordPot a p i) (wordPot a p j - m)
    (wordPot a p j - wordPot a p i) (Z i j) (hZ i j) (fun h => by have := hst i h; omega)
    (fun h => by have := hend j h; omega)
  have e' : wordPot a p j - wordPot a p i + ((d : ℕ) : ℤ) - (wordPot a p j - m) -
      -wordPot a p i = m + ((d : ℕ) : ℤ) := by ring
  rw [e'] at e
  rw [← e]
  simp only [layerSys, lev]

/-- **Consecutive primary coefficients.** Let `f ≠ 0` have full canonical form `(p, α, M, β)` at
costs `a`, with least primary value `m = ρ(p_{j₀})` (`firstTerm β = some j₀`), and let `L ≥ 0`.
The leveled system `layerSys` of dimension `n (L + 1)` has square `Q` invertible over `k((F))`, and
its output `d` is the coefficient of `f` at primary value `m + d`, for `d = 0, …, L`. The square
is `I - ∑_ℓ M^lev_ℓ [ℓ]`, block upper triangular in the levels, with diagonal blocks
`I - ∑_ℓ M⁰_ℓ [ℓ]` (the square of the tight transitions). -/
theorem layers (f : SeriesField k ι a)
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) {j₀ : Fin n}
    (hj : firstTerm β = some j₀) (L : ℕ) :
    IsLeast {d | valPart a d f ≠ 0} (wordPot a p j₀) ∧
    (∃ Qi, (layerSys a p α β M (wordPot a p j₀) L).square a * Qi = 1 ∧
      Qi * (layerSys a p α β M (wordPot a p j₀) L).square a = 1 ∧
      ∀ d : Fin (L + 1), ((layerSys a p α β M (wordPot a p j₀) L).outMat a * Qi *
        (layerSys a p α β M (wordPot a p j₀) L).inMat a) () d =
          valPart a (wordPot a p j₀ + d) f) ∧
    (layerSys a p α β M (wordPot a p j₀) L).Q₀ = 1 ∧
    (∀ ℓ x y, y.2 < x.2 → (layerSys a p α β M (wordPot a p j₀) L).Qℓ ℓ x y = 0) ∧
    (∀ ℓ i j s, (layerSys a p α β M (wordPot a p j₀) L).Qℓ ℓ (i, s) (j, s) =
      -(tightRep a (LinRep.ofData α M β) (wordPot a p)).trans ℓ i j) ∧
    Fintype.card (Fin n × Fin (L + 1)) = n * (L + 1) := by
  have hwf := hwf_of_isFullCanon f h
  have hc := h.positiveCycles a hwf
  have hMM := trans_mul_inv_of_isFullCanon f h
  have hP := lossNonneg_of_isFullCanon f h
  set R := LinRep.ofData α M β
  set P := wordPot a p
  set Z := R.stackSeries hc
  have hZ1 : Z * (1 - R.letterMat a) = 1 := R.stackSeries_mul hc
  have hZ2 : (1 - R.letterMat a) * Z = 1 :=
    (entries_mem_of_mul_eq_one (rationalClosure k ι a) (one_sub_letterMat_mem a R) hZ1).2
  have hAZ : Above P Z := isAbove_stackSeries hP hc hMM
  have hAN : Above P (1 - R.letterMat a) := fun i j => by
    refine IsAbove.sub ?_ (isAbove_sum _ fun ℓ _ => ?_)
    · rw [Matrix.one_apply]
      split_ifs with hij
      · rw [hij, sub_self]; exact isHomog_one.isAbove
      · exact isAbove_zero _
    · by_cases hm : M ℓ i j = 0
      · change IsAbove _ ((MNSeries.of (wordElt a [ℓ]) : SeriesField k ι a) * C (M ℓ i j))
        rw [hm, map_zero, mul_zero]
        exact isAbove_zero _
      · have := hP ℓ i j hm
        unfold loss at this
        exact ((isHomog_letterVal (k := k) (a := a) ℓ).mul (isHomog_C (M ℓ i j))).isAbove.mono
          (by omega)
  have hspec := h.firstTerm_spec hwf hj
  have hend : ∀ j, β j ≠ 0 → P j₀ ≤ P j := fun j hb => by
    have hfj : (CentralCoeffs.free k a).wordCoeff f (p j) ≠ 0 := by rwa [← h.term j]
    exact rho_le_of_wordPrec a (hspec.2.2 _ hfj)
  refine ⟨isLeast_valPart f h hj, ⟨lev P L Z, ?_, ?_, fun d => ?_⟩, rfl, fun ℓ x y hxy => ?_,
    fun ℓ i j s => ?_, by simp⟩
  · rw [layerSys_square, ← lev_mul hAN hAZ, hZ2, lev_one]
  · rw [layerSys_square, ← lev_mul hAZ hAN, hZ1, lev_one]
  · rw [layerSys_out a p α β M hAZ (fun i hi => wordPot_le_zero_of_start f h hi) hend d,
      ← eq_uZv_of_isFullCanon f h hwf hMM]
  · change -levTrans a p M L ℓ x y = 0
    rw [levTrans_lower a p α β M hP L ℓ x y hxy, neg_zero]
  · change -levTrans a p M L ℓ (i, s) (j, s) = _
    rw [levTrans_diag a p α β M]

end Counting
