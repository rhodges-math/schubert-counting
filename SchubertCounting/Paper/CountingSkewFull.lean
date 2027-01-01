module

public import SchubertCounting.SkewFields.FullLeast

/-!
# Testing and computing full canonical representations

Words are strings in the letters `(i, true) = Uᵢ`, `(i, false) = Uᵢ⁻¹` (alphabet `𝒜 = ι × Bool`,
listed by `alphabet`), ordered by `≺ = SkewFields.wordPrec a`. Data `(p, α, M, β)` of dimension
`n` represent `w ↦ α M_w β`. The algorithms are `SkewFields.canonTest` (the test),
`SkewFields.canonForm` (canonical form), the direct sum `SkewFields.sumStart`, `sumTrans`,
`sumTerm` (sums and differences), `SkewFields.eqTest` (equality) and `SkewFields.firstTerm`
(first term).

* `full_sub`: differences of series in canonical form.
* `full_firstTerm`, `full_firstTerm_none`: the first nonzero term and the
  least primary value.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι]

/-- The letters of `𝒜 = ι × Bool` as a list. -/
noncomputable def alphabet (ι : Type*) [Fintype ι] : List (ι × Bool) :=
  (Finset.univ : Finset (ι × Bool)).toList

omit [LinearOrder ι] [WellFoundedLT ι] [DecidableEq ι] in
/-- Every letter lies in the alphabet. -/
theorem mem_alphabet (ℓ : ι × Bool) : ℓ ∈ alphabet ι := Finset.mem_toList.2 (Finset.mem_univ ℓ)

/-- The inverse letter: `Uᵢ ↔ Uᵢ⁻¹`. -/
def invLetter (ℓ : ι × Bool) : ι × Bool := (ℓ.1, !ℓ.2)

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- A word containing a letter followed by its inverse is not reduced. -/
theorem not_isReduced_invLetter (u v : List (ι × Bool)) (ℓ : ι × Bool) :
    ¬FreeGroup.IsReduced (u ++ ℓ :: invLetter ℓ :: v) := fun h => by
  have hi : [ℓ, invLetter ℓ] <:+: u ++ ℓ :: invLetter ℓ :: v := ⟨u, v, by simp⟩
  have := h.infix hi
  simp [FreeGroup.IsReduced, invLetter] at this

omit [Fintype ι] [DecidableEq ι] in
/-- The order `≺` is compatible with appending a common suffix. -/
theorem hR_wordPrec (a : ι → ℤ) :
    ∀ u v w, wordPrec a u v → wordPrec a (u ++ w) (v ++ w) :=
  fun _ _ w h => wordLt_append_right h w

omit [DecidableEq k] [Fintype ι] in
/-- The coefficient of a negated series is the negated coefficient. -/
theorem wordCoeff_neg (a : ι → ℤ) (g : SeriesField k ι a) (w : List (ι × Bool)) :
    (CentralCoeffs.free k a).wordCoeff (-g) w = -(CentralCoeffs.free k a).wordCoeff g w := by
  have h0 := CentralCoeffs.wordCoeff_add (CentralCoeffs.free k a) g (-g) w
  rw [add_neg_cancel, CentralCoeffs.wordCoeff_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

omit [DecidableEq k] [Fintype ι] in
/-- The direct sum of representations represents the sum of the series. -/
theorem wordCoeff_sum_rep (a : ι → ℤ) {f g : SeriesField k ι a} {n₁ n₂ : ℕ}
    {Rf : LinRep k (ι × Bool) (Fin n₁)} {Rg : LinRep k (ι × Bool) (Fin n₂)}
    (hf : (CentralCoeffs.free k a).wordCoeff f = Rf.eval)
    (hg : (CentralCoeffs.free k a).wordCoeff g = Rg.eval) :
    (CentralCoeffs.free k a).wordCoeff (f + g) =
      (LinRep.ofData (sumStart Rf.start Rg.start) (sumTrans Rf.trans Rg.trans)
        (sumTerm Rf.term Rg.term)).eval := by
  funext w
  rw [LinRep.eval_ofData, eval_sumRep, CentralCoeffs.wordCoeff_add, ← linRep_eval_eq_vecMul,
    ← hf, ← linRep_eval_eq_vecMul, ← hg]

omit [DecidableEq k] [Fintype ι] in
/-- The direct sum with the second terminal column negated represents the difference. -/
theorem wordCoeff_diff_rep (a : ι → ℤ) {f g : SeriesField k ι a} {n₁ n₂ : ℕ}
    {Rf : LinRep k (ι × Bool) (Fin n₁)} {Rg : LinRep k (ι × Bool) (Fin n₂)}
    (hf : (CentralCoeffs.free k a).wordCoeff f = Rf.eval)
    (hg : (CentralCoeffs.free k a).wordCoeff g = Rg.eval) :
    (CentralCoeffs.free k a).wordCoeff (f - g) =
      (LinRep.ofData (sumStart Rf.start Rg.start) (sumTrans Rf.trans Rg.trans)
        (sumTerm Rf.term (-Rg.term))).eval := by
  funext w
  rw [LinRep.eval_ofData, eval_sumRep, sub_eq_add_neg, CentralCoeffs.wordCoeff_add,
    wordCoeff_neg, dotProduct_neg, ← linRep_eval_eq_vecMul, ← hf, ← linRep_eval_eq_vecMul, ← hg]

/-- **Differences in canonical form**: `canonForm` of the direct sum with the second terminal
column negated is the full canonical representation of `f - g`. -/
theorem full_sub (a : ι → ℤ) {f g : SeriesField k ι a} {n₁ n₂ : ℕ}
    {Rf : LinRep k (ι × Bool) (Fin n₁)} {Rg : LinRep k (ι × Bool) (Fin n₂)}
    (hf : (CentralCoeffs.free k a).wordCoeff f = Rf.eval)
    (hg : (CentralCoeffs.free k a).wordCoeff g = Rg.eval) :
    let C := canonForm (alphabet ι) (wordPrec a) (sumStart Rf.start Rg.start)
      (sumTrans Rf.trans Rg.trans) (sumTerm Rf.term (-Rg.term))
    IsFullCanon ((CentralCoeffs.free k a).wordCoeff (f - g)) (wordPrec a) C.words C.rep.start
      C.rep.trans C.rep.term := by
  intro C
  have e := wordCoeff_diff_rep a hf hg
  rw [e]
  exact canonForm_isFullCanon_eval mem_alphabet (hR_wordPrec a) _
    (e ▸ wellFounded_wordCoeff a _ (f - g) e)

omit [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] in
/-- Every element of the cost group is the element of its reduced word. -/
theorem wordElt_toWord (a : ι → ℤ) (x : CostGroup ι a) :
    wordElt a (FreeGroup.toWord (CostGroup.toFreeGroup x)) = x := by
  rw [wordElt_eq_wordProd, wordProd_freeLetter, FreeGroup.mk_toWord]
  rfl

omit [DecidableEq k] in
/-- Series with the same coefficient function are equal. -/
theorem series_ext_wordCoeff (a : ι → ℤ) {f g : SeriesField k ι a}
    (h : (CentralCoeffs.free k a).wordCoeff f = (CentralCoeffs.free k a).wordCoeff g) : f = g := by
  ext x
  have := congrFun h (FreeGroup.toWord (CostGroup.toFreeGroup x))
  simpa only [wordCoeff_free, FreeGroup.isReduced_toWord, ite_true, wordElt_toWord] using this

/-- **The first term of a series in canonical form**: for a series in full canonical form,
the first state `j` with `βⱼ ≠ 0` gives the least group element `[pⱼ]` of the support, with
coefficient `βⱼ`; its primary value is the least primary value, `min {ρ(pᵢ) | βᵢ ≠ 0}`. -/
theorem full_firstTerm (a : ι → ℤ) (f : SeriesField k ι a) {n : ℕ}
    {p : Fin n → List (ι × Bool)} {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) {j : Fin n}
    (hj : firstTerm β = some j) :
    f.coeff (wordElt a (p j)) = β j ∧ β j ≠ 0 ∧
      (∀ x, f.coeff x ≠ 0 → wordElt a (p j) ≤ x) ∧
      (∀ x, f.coeff x ≠ 0 → rho a (FreeGroup.mk (p j)) ≤ rho a (CostGroup.toFreeGroup x)) ∧
      ∀ i, β i ≠ 0 → rho a (FreeGroup.mk (p j)) ≤ rho a (FreeGroup.mk (p i)) := by
  have hf : (CentralCoeffs.free k a).wordCoeff f = (LinRep.ofData α M β).eval :=
    funext fun w => by rw [LinRep.eval_ofData, h.eval]
  have hwf := wellFounded_wordCoeff a _ f hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.leastPrimary a hwf hj
  have hw : ∀ x, f.coeff x ≠ 0 →
      (CentralCoeffs.free k a).wordCoeff f (FreeGroup.toWord (CostGroup.toFreeGroup x)) ≠ 0 :=
    fun x hx => by
      simpa only [wordCoeff_free, FreeGroup.isReduced_toWord, ite_true, wordElt_toWord] using hx
  have hred : FreeGroup.IsReduced (p j) := by
    by_contra hn
    exact h2 (h1 ▸ CentralCoeffs.wordCoeff_of_not_isReduced _ hn)
  refine ⟨?_, h2, fun x hx => ?_, fun x hx => ?_, h5⟩
  · rw [← h1, wordCoeff_free]; simp only [hred, ite_true]
  · rcases h3 _ (hw x hx) with e | e
    · rw [e, wordElt_toWord]
    · have := wordProd_le_of_wordLt e
      rwa [← wordElt_eq_wordProd, ← wordElt_eq_wordProd, wordElt_toWord] at this
  · have := h4 _ (hw x hx)
    rwa [FreeGroup.mk_toWord] at this

/-- A series in full canonical form with no nonzero terminal entry is zero. -/
theorem full_firstTerm_none (a : ι → ℤ) (f : SeriesField k ι a) {n : ℕ}
    {p : Fin n → List (ι × Bool)} {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hj : firstTerm β = none) : f = 0 := by
  refine series_ext_wordCoeff a (funext fun w => ?_)
  rw [h.eq_zero_of_firstTerm hj w, CentralCoeffs.wordCoeff_zero]

end Counting
