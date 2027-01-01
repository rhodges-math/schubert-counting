module

public import SchubertCounting.SkewFields.FullLeast
public import SchubertCounting.SkewFields.InverseMain
public import SchubertCounting.SkewFields.Systems
public import SchubertCounting.SkewFields.Closure

/-! # A series in full canonical form lies in `𝔻`

Let `f ∈ k((F))` have full canonical representation `(p, α, M, β)` for `≺`. Its transitions
satisfy `M_ℓ M_{ℓ⁻¹} = 0` and it has positive cycles, so the path sums
`Z = SkewFields.LinRep.stackSeries` (with all return sums equal to `I`) satisfy
`Z (I - ∑_ℓ M_ℓ [ℓ]) = I`, and `f = α Z β` (`SkewFields.eq_uZv_of_isFullCanon`).

The matrix `I - ∑_ℓ M_ℓ [ℓ]` has entries in the rational closure `𝔻` (at costs `a`). A square
over `𝔻` with a left inverse over the series ring has zero right kernel over `𝔻`, hence is
invertible over `𝔻`, and its inverse is `Z` (`SkewFields.entries_mem_of_mul_eq_one`). Hence
`f ∈ 𝔻` (`SkewFields.mem_rationalClosure_of_isFullCanon`), and `f` is the rational expression
`α (I - ∑_ℓ M_ℓ [ℓ])⁻¹ β`.
-/

@[expose] public section

namespace SkewFields

open Matrix LinRep

section Unit

variable {D : Type*} [DivisionRing D] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A square over a division subring `S` with a left inverse `Z` over `D` is invertible over `S`,
with inverse `Z`: the entries of `Z` lie in `S`, and `A Z = 1`. -/
theorem entries_mem_of_mul_eq_one (S : Subfield D) {A Z : Matrix σ σ D}
    (hA : ∀ i j, A i j ∈ S) (hZ : Z * A = 1) : (∀ i j, Z i j ∈ S) ∧ A * Z = 1 := by
  set A' : Matrix σ σ S := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hmap : A'.map S.subtype = A := Matrix.ext fun _ _ => rfl
  have hker : ∀ x : σ → S, A' *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 : A *ᵥ (fun i => (x i : D)) = 0 := by
      funext i
      have := congrArg Subtype.val (congrFun hx i)
      simpa [mulVec, dotProduct, A'] using this
    have h2 : (fun i => (x i : D)) = 0 := by
      rw [← one_mulVec (fun i => (x i : D)), ← hZ, ← mulVec_mulVec, h1, mulVec_zero]
    funext i
    exact Subtype.ext (congrFun h2 i)
  obtain ⟨u, hu⟩ := (isUnit_iff_mulVec_eq_zero A').2 hker
  set B : Matrix σ σ D := (↑u⁻¹ : Matrix σ σ S).map S.subtype
  have hAB : A * B = 1 := by
    have := congrArg (fun N : Matrix σ σ S => N.map S.subtype) u.mul_inv
    rw [Matrix.map_mul, hu, hmap, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  have hZB : Z = B := by rw [← Matrix.mul_one Z, ← hAB, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
  refine ⟨fun i j => ?_, hZB ▸ hAB⟩
  rw [hZB]
  exact ((↑u⁻¹ : Matrix σ σ S) i j).2

end Unit

variable {k ι : Type*} [Field k] [DecidableEq k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι]
  [DecidableEq ι] (a : ι → ℤ)

omit [DecidableEq k] [Fintype ι] [DecidableEq ι] in
/-- Every letter `[ℓ]`, inverse letters included, lies in `𝔻`. -/
theorem of_wordElt_mem (ℓ : ι × Bool) :
    (MNSeries.of (wordElt a [ℓ]) : SeriesField k ι a) ∈ rationalClosure k ι a := by
  have hU : ∀ i, (SeriesField.U a i : SeriesField k ι a) ∈ rationalClosure k ι a :=
    fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  obtain ⟨i, _ | _⟩ := ℓ
  · have e : wordElt a [(i, false)] = (CostGroup.ofFreeGroup a (FreeGroup.of i))⁻¹ := by
      rw [wordElt_eq_wordProd, wordProd_freeLetter, ← map_inv]
      rfl
    have hinv : (MNSeries.of (CostGroup.ofFreeGroup a (FreeGroup.of i))⁻¹ : SeriesField k ι a) =
        (SeriesField.U a i)⁻¹ := by
      refine (eq_inv_of_mul_eq_one_left ?_)
      rw [SeriesField.U, ← map_mul, inv_mul_cancel, map_one]
    rw [e, hinv]
    exact inv_mem (hU i)
  · have e : wordElt a [(i, true)] = CostGroup.ofFreeGroup a (FreeGroup.of i) := by
      rw [wordElt_eq_wordProd, wordProd_freeLetter]
      rfl
    rw [e]
    exact hU i

omit [DecidableEq k] [Fintype ι] [DecidableEq ι] in
/-- The constants lie in `𝔻`. -/
theorem C_mem (c : k) : (MNSeries.C c : SeriesField k ι a) ∈ rationalClosure k ι a :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

omit [DecidableEq k] [DecidableEq ι] in
/-- The entries of `I - ∑_ℓ M_ℓ [ℓ]` lie in `𝔻`. -/
theorem one_sub_letterMat_mem {n : ℕ} (R : LinRep k (ι × Bool) (Fin n)) (i j : Fin n) :
    (1 - R.letterMat a) i j ∈ rationalClosure k ι a := by
  refine sub_mem ?_ ?_
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact sum_mem fun ℓ _ => mul_mem (of_wordElt_mem a ℓ) (C_mem a _)

variable {a}

omit [DecidableEq k] in
/-- A series in full canonical form is `α Z β` for the path sums `Z`, which satisfy
`Z (I - ∑_ℓ M_ℓ [ℓ]) = I`. -/
theorem eq_uZv_of_isFullCanon (f : SeriesField k ι a) {n : ℕ} {p : Fin n → List (ι × Bool)}
    {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hwf : WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff f (p ++ s)) ≠ 0 ∧ wordPrec a p q)
    (hMM : ∀ ℓ, M ℓ * M (letterInv ℓ) = 0) :
    f = uZv α β ((LinRep.ofData α M β).stackSeries (h.positiveCycles a hwf)) := by
  set R := LinRep.ofData α M β
  have hst : R.stackMat = fun _ => 1 := R.stackMat_eq_one hMM
  refine MNSeries.coeff_injective (funext fun g => ?_)
  have key := congrFun (R.wordCoeff_row_stackSeries_col (h.positiveCycles a hwf))
    ((costProj a).π g).toWord
  rw [coeff_eq_wordCoeff, coeff_eq_wordCoeff]
  refine Eq.trans ?_ key.symm
  rw [eval_filter, ite_eq_left FreeGroup.isReduced_toWord, eval_collect_vec, h.eval]
  rw [LinRep.stackProd, hst]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [dotProduct_mulVec]
  rfl

omit [DecidableEq k] in
/-- `≺` is well founded on the prefixes with nonzero derivative of a series in full canonical form.
-/
theorem hwf_of_isFullCanon (f : SeriesField k ι a) {n : ℕ} {p : Fin n → List (ι × Bool)}
    {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) :
    WellFounded fun p q =>
      (fun s => (CentralCoeffs.free k a).wordCoeff f (p ++ s)) ≠ 0 ∧ wordPrec a p q :=
  wellFounded_wordCoeff a (LinRep.ofData α M β) f
    (funext fun w => by rw [LinRep.eval_ofData, h.eval])

/-- The transitions of a full canonical representation satisfy `M_ℓ M_{ℓ⁻¹} = 0`. -/
theorem trans_mul_inv_of_isFullCanon (f : SeriesField k ι a) {n : ℕ}
    {p : Fin n → List (ι × Bool)} {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) (ℓ : ι × Bool) :
    M ℓ * M (letterInv ℓ) = 0 := by
  have hl : ∀ ℓ, ℓ ∈ (Finset.univ : Finset (ι × Bool)).toList :=
    fun ℓ => Finset.mem_toList.2 (Finset.mem_univ ℓ)
  have hred : ∀ u ℓ v, (CentralCoeffs.free k a).wordCoeff f (u ++ ℓ :: letterInv ℓ :: v) = 0 := by
    intro u ℓ v
    refine CentralCoeffs.wordCoeff_of_not_isReduced _ fun hr => ?_
    have hi : [ℓ, letterInv ℓ] <:+: u ++ ℓ :: letterInv ℓ :: v := ⟨u, v, by simp⟩
    have := hr.infix hi
    simp [FreeGroup.IsReduced, letterInv] at this
  have hR : ∀ u v w, wordPrec a u v → wordPrec a (u ++ w) (v ++ w) :=
    fun _ _ w h => wordLt_append_right h w
  have ht := canonTest_complete (inv := letterInv) hl hR h
    (hwf_of_isFullCanon f h) hred
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := canonTest_eq_true.1 ht
  exact Matrix.ext fun i j => h8 ℓ (hl ℓ) i j

/-- **A series in full canonical form lies in `𝔻`**: a series in full canonical form lies in the
rational closure `𝔻`; it is `α Z β` where `Z`, with entries in `𝔻`, is the two-sided inverse of
`I - ∑_ℓ M_ℓ [ℓ]`. -/
theorem mem_rationalClosure_of_isFullCanon (f : SeriesField k ι a) {n : ℕ}
    {p : Fin n → List (ι × Bool)} {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
    (h : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) :
    f ∈ rationalClosure k ι a ∧ ∃ Z : Matrix (Fin n) (Fin n) (SeriesField k ι a),
      (∀ i j, Z i j ∈ rationalClosure k ι a) ∧
      Z * (1 - (LinRep.ofData α M β).letterMat a) = 1 ∧
      (1 - (LinRep.ofData α M β).letterMat a) * Z = 1 ∧ f = uZv α β Z := by
  have hwf := hwf_of_isFullCanon f h
  set Z := (LinRep.ofData α M β).stackSeries (h.positiveCycles a hwf)
  have hZ : Z * (1 - (LinRep.ofData α M β).letterMat a) = 1 :=
    (LinRep.ofData α M β).stackSeries_mul _
  obtain ⟨hmem, hright⟩ := entries_mem_of_mul_eq_one (rationalClosure k ι a)
    (one_sub_letterMat_mem a (LinRep.ofData α M β)) hZ
  have hf := eq_uZv_of_isFullCanon f h hwf (trans_mul_inv_of_isFullCanon f h)
  refine ⟨?_, Z, hmem, hZ, hright, hf⟩
  rw [hf, uZv]
  simp only [Matrix.mul_apply, rowS, colS, Matrix.of_apply]
  exact sum_mem fun j _ => mul_mem (sum_mem fun i _ => mul_mem (C_mem a _) (hmem i j))
    (C_mem a _)

end SkewFields
