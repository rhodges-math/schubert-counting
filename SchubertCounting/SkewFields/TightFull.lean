module

public import SchubertCounting.SkewFields.TightSystem

/-! # Primary coefficients of a series in full canonical form

Let `f ∈ k((F))` have full canonical representation `(p, α, M, β)` for `≺`, and put
`P i = ρ(pᵢ)` (`SkewFields.wordPot`). The state order makes the losses nonnegative
(`SkewFields.lossNonneg_of_isFullCanon`) and the start states have `P i ≤ 0`.

* `SkewFields.primary_of_isFullCanon`: the tight path sums `T` are the two-sided inverse
  of `I - ∑ M⁰_ℓ [ℓ]`, with entries in `𝔻`; every coefficient `f_d` at a primary value `d` is
  the expression `SkewFields.primaryExpr` in the letters and `T`, and lies in `𝔻`.
* `SkewFields.least_of_isFullCanon`: for `f ≠ 0`, with `j` the first state with `βⱼ ≠ 0`, the
  least primary value of `f` is `d₀ = ρ(pⱼ)`, and `f_{d₀} = α⁰ T β⁰`, where `α⁰` keeps
  the starts of zero loss and `β⁰` the terminal entries of value `d₀`. It is the output of the
  linear system `SkewFields.tightPencil` of size `n (1 + |ι|)`.
-/

@[expose] public section

namespace SkewFields

open Matrix LinRep MNSeries

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] {a : ι → ℤ} {n : ℕ} {p : Fin n → List (ι × Bool)} {α β : Fin n → k}
  {M : ι × Bool → Matrix (Fin n) (Fin n) k}

variable (a) in
/-- The potential of the canonical words: `P i = ρ(pᵢ)`. -/
def wordPot (p : Fin n → List (ι × Bool)) (i : Fin n) : ℤ := rho a (FreeGroup.mk (p i))

omit [DecidableEq k] in
/-- The state order makes the losses of a full canonical representation nonnegative. -/
theorem lossNonneg_of_isFullCanon (f : SeriesField k ι a)
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) :
    LossNonneg a (LinRep.ofData α M β) (wordPot a p) := by
  intro ℓ i j hij
  have := rho_le_of_wordPrec a (h.trans_ne_zero (hwf_of_isFullCanon f h) hij)
  rw [← FreeGroup.mul_mk, rho_mul] at this
  unfold loss wordPot
  omega

omit [DecidableEq k] in
/-- A start state `i` (`αᵢ ≠ 0`) has `ρ(pᵢ) ≤ 0`: its start loss `-ρ(pᵢ)` is nonnegative. -/
theorem wordPot_le_zero_of_start (f : SeriesField k ι a)
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) {i : Fin n}
    (hi : α i ≠ 0) : wordPot a p i ≤ 0 := by
  have := rho_le_of_wordPrec a (h.start_ne_zero (hwf_of_isFullCanon f h) hi)
  rwa [rho_mk_nil] at this

/-- **The primary coefficients lie in `𝔻`**: the tight path sums `T` invert `I - ∑ M⁰_ℓ [ℓ]`
over `𝔻`, and every primary coefficient `f_d` is the expression `Φ_d` in the letters and `T`; in
particular `f_d ∈ 𝔻`. -/
theorem primary_of_isFullCanon (f : SeriesField k ι a)
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) :
    ∃ T : Matrix (Fin n) (Fin n) (SeriesField k ι a),
      (∀ i j, T i j ∈ rationalClosure k ι a) ∧
      T * (1 - (tightRep a (LinRep.ofData α M β) (wordPot a p)).letterMat a) = 1 ∧
      (1 - (tightRep a (LinRep.ofData α M β) (wordPot a p)).letterMat a) * T = 1 ∧
      ∀ d, valPart a d f =
        primaryExpr a (LinRep.ofData α M β) (wordPot a p) (letterVal a) T d ∧
        valPart a d f ∈ rationalClosure k ι a := by
  have hwf := hwf_of_isFullCanon f h
  have hc := h.positiveCycles a hwf
  have hMM := trans_mul_inv_of_isFullCanon f h
  have hP := lossNonneg_of_isFullCanon f h
  have hT := (tightRep a (LinRep.ofData α M β) (wordPot a p)).stackSeries_mul
    (positiveCycles_tightRep (wordPot a p) hc)
  obtain ⟨hmem, hT'⟩ := entries_mem_of_mul_eq_one (rationalClosure k ι a)
    (one_sub_letterMat_mem a _) hT
  have hf := eq_uZv_of_isFullCanon f h hwf hMM
  refine ⟨_, hmem, hT, hT', fun d => ?_⟩
  have e : valPart a d f = primaryExpr a (LinRep.ofData α M β) (wordPot a p) (letterVal a)
      ((tightRep a (LinRep.ofData α M β) (wordPot a p)).stackSeries
        (positiveCycles_tightRep (wordPot a p) hc)) d := by
    rw [hf]
    exact valPart_uZv_eq_primaryExpr hP hc hMM d
  refine ⟨e, ?_⟩
  rw [e]
  exact primaryExpr_mem (rationalClosure k ι a).toSubring _ _ (fun ℓ => of_wordElt_mem a ℓ) hmem
    (fun c => C_mem a c) d

variable (a) in
/-- The starts of zero loss: `α⁰ᵢ = αᵢ` if `ρ(pᵢ) = 0`, else `0`. -/
def zeroStart (p : Fin n → List (ι × Bool)) (α : Fin n → k) (i : Fin n) : k :=
  if wordPot a p i = 0 then α i else 0

variable (a) in
/-- The terminal entries of value `d`: `β⁰ⱼ = βⱼ` if `ρ(pⱼ) = d`, else `0`. -/
def valTerm (p : Fin n → List (ι × Bool)) (β : Fin n → k) (d : ℤ) (j : Fin n) : k :=
  if wordPot a p j = d then β j else 0

/-- With `j` the first state with `βⱼ ≠ 0`, `ρ(pⱼ)` is the least primary value of `f`. -/
theorem isLeast_valPart (f : SeriesField k ι a)
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) {j₀ : Fin n}
    (hj : firstTerm β = some j₀) : IsLeast {d | valPart a d f ≠ 0} (wordPot a p j₀) := by
  obtain ⟨h1, h2, -, h4, -⟩ := h.leastPrimary a (hwf_of_isFullCanon f h) hj
  refine ⟨fun h0 => ?_, fun d hd => ?_⟩
  · have hred : FreeGroup.IsReduced (p j₀) := by
      by_contra hr
      exact h2 (h1 ▸ CentralCoeffs.wordCoeff_of_not_isReduced _ hr)
    have := congrArg (fun x => MNSeries.coeff x (wordElt a (p j₀))) h0
    simp only [coeff_valPart, cval_wordElt, wordPot, ite_true, coeff_zero] at this
    rw [coeff_eq_wordCoeff, wordElt, (costProj a).π_σ, FreeGroup.toWord_mk, hred.reduce_eq,
      h1] at this
    exact h2 this
  · obtain ⟨g, hg⟩ : ∃ g, (valPart a d f).coeff g ≠ 0 := by
      by_contra hn
      simp only [not_exists, not_not] at hn
      exact hd (MNSeries.coeff_injective (funext hn))
    rw [coeff_valPart] at hg
    split_ifs at hg with hgd
    · rw [coeff_eq_wordCoeff] at hg
      have := h4 _ hg
      rw [FreeGroup.mk_toWord] at this
      rw [← hgd]
      exact this
    · exact absurd rfl hg

/-- **The least primary coefficient**: for `f ≠ 0`, with `j` the first state with
`βⱼ ≠ 0`, `d₀ = ρ(pⱼ)` is the least primary value of `f`, and `f_{d₀} = α⁰ T β⁰` with `T` the
tight inverse. It is the output of the linear system `SkewFields.tightPencil` (an affine
pencil in the letters `U_i`, of size `n (1 + |ι|)`), whose matrix is invertible over `k((F))`. -/
theorem least_of_isFullCanon (f : SeriesField k ι a)
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) {j₀ : Fin n}
    (hj : firstTerm β = some j₀) :
    IsLeast {d | valPart a d f ≠ 0} (wordPot a p j₀) ∧
    ∃ T : Matrix (Fin n) (Fin n) (SeriesField k ι a),
      T * (1 - (tightRep a (LinRep.ofData α M β) (wordPot a p)).letterMat a) = 1 ∧
      (1 - (tightRep a (LinRep.ofData α M β) (wordPot a p)).letterMat a) * T = 1 ∧
      valPart a (wordPot a p j₀) f = ∑ i, ∑ j,
        C (zeroStart a p α i) * T i j * C (valTerm a p β (wordPot a p j₀) j) ∧
      IsUnit (evalPencil (tightPencil (tightRep a (LinRep.ofData α M β) (wordPot a p)))
        (SeriesField.U (k := k) a)) ∧
      evalPencil (tightPencil (tightRep a (LinRep.ofData α M β) (wordPot a p)))
          (SeriesField.U (k := k) a) *ᵥ tightSol T (valTerm a p β (wordPot a p j₀)) =
        constCol (tightIn (valTerm a p β (wordPot a p j₀))) ∧
      ∑ c, algebraMap k _ (tightOut (zeroStart a p α) c) *
          tightSol T (valTerm a p β (wordPot a p j₀)) c = valPart a (wordPot a p j₀) f := by
  obtain ⟨-, h2, -, -, h5⟩ := h.leastPrimary a (hwf_of_isFullCanon f h) hj
  obtain ⟨T, -, hT, hT', hd⟩ := primary_of_isFullCanon f h
  have hval : valPart a (wordPot a p j₀) f = ∑ i, ∑ j,
      C (zeroStart a p α i) * T i j * C (valTerm a p β (wordPot a p j₀) j) := by
    rw [(hd _).1, primaryExpr]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [zeroStart, valTerm, LinRep.ofData]
    by_cases hi : α i = 0
    · simp [hi]
    by_cases hj' : β j = 0
    · simp [hj']
    have hPi := wordPot_le_zero_of_start f h hi
    have hPj : wordPot a p j₀ ≤ wordPot a p j := h5 j hj'
    by_cases e : wordPot a p i = 0 ∧ wordPot a p j = wordPot a p j₀
    · rw [ite_eq_left (by omega), ite_eq_left e.1, ite_eq_left e.2,
        show (wordPot a p j₀ - (wordPot a p j - wordPot a p i)).toNat = 0 by omega]
      simp [primaryAux]
      rfl
    · rw [ite_eq_right (by omega)]
      by_cases e1 : wordPot a p i = 0
      · rw [ite_eq_right (show ¬wordPot a p j = wordPot a p j₀ from fun h' => e ⟨e1, h'⟩)]
        simp
      · rw [ite_eq_right e1]; simp
  obtain ⟨hs1, hs2⟩ := tightPencil_solution (tightRep a (LinRep.ofData α M β) (wordPot a p)) hT'
    (zeroStart a p α) (valTerm a p β (wordPot a p j₀))
  exact ⟨isLeast_valPart f h hj, T, hT, hT', hval,
    isUnit_tightPencil (tightRep a (LinRep.ofData α M β) (wordPot a p)) hT, hs1,
    hs2.trans hval.symm⟩

end SkewFields
