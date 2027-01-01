module

public import SchubertCounting.Paper.CountingDigitsWinRank
public import SchubertCounting.Paper.CountingDigitsWindow
public import SchubertCounting.Paper.CountingDigitsBounded

/-!
# The least pair in the specified range

Integral incidences `F_f` (`A f`) and initial columns `Σ₁` with `Σ₁𝒪^s ⊆ π^{-l}𝒪^s`. Both
lattices are constrained to lie between `π^l𝒪^s` and `π^{-l}𝒪^s`. In the window `E_l` the maps
`F̂_f = truncMat (2l) F_f` and the shift commute, `W` is the image of `Σ₁𝒪^s`, `X` is the smallest
maximizer of `d` for the maps `C_f : E_l → E_l → E_l/W` and `Y = W + ∑_f F̂_f X`.

* `finrank_winImg`: a lattice in the range of volume `v` has image of dimension `ls - v`;
* **The least pair in the specified range** (`finiteRange_least`): the inverse images `V`, `R` of
  `X`, `Y` form the least maximizing pair in the specified range with `Σ₁𝒪^s ⊆ R`, and their
  objective is `d(X) - dim W`.

That the inverse images are lattices is the triangular basis argument for right `𝒪`-closed sets
between two multiples of `𝒪^s` (`isLattice_of_isWin`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- A lattice is right `𝒪`-closed. -/
theorem isRClosed_of_isLattice {V : Set (Fin s → Laur D)} (hV : IsLattice V) : IsRClosed V := by
  obtain ⟨G, -, rfl⟩ := hV
  exact isRClosed_latOf G

/-- **Volume and dimension**: a lattice `V` with `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s` and `vol V = v` has
image of dimension `ls - v` in `E_l`. -/
theorem finrank_winImg {l : ℕ} {V : Set (Fin s → Laur D)} (hW : IsWin l V) {v : ℤ}
    (hv : HasVol V v) : (finrank Dᵐᵒᵖ (winImg l V) : ℤ) = l * s - v := by
  obtain ⟨G, hGu, rfl, hGo⟩ := hv
  set G' := (diagonal fun _ : Fin s => (piPow l : Laur D)) * G with hG'
  have hGint : IsIntMat G' := by
    intro i j
    have hx : G *ᵥ Pi.single j 1 ∈ latOf G :=
      ⟨Pi.single j 1, fun c => by
        by_cases h : c = j
        · subst h; rw [Pi.single_eq_same]; exact isIntL_one
        · rw [Pi.single_eq_of_ne h]; exact isIntL_zero, rfl⟩
    have := (mem_piLat_iff_int.1 (hW.2 hx)) i
    rw [neg_neg, mulVec_single_apply, mul_one] at this
    rwa [hG', diagonal_mul]
  have hdiag : IsOrdDet (diagonal fun _ : Fin s => (piPow l : Laur D)) (s * l) :=
    ⟨1, 1, fun _ => l, isIntUnit_one, isIntUnit_one, by rw [Matrix.one_mul, Matrix.mul_one],
      by simp [Finset.sum_const, Finset.card_univ]⟩
  have hG'o : IsOrdDet G' (s * l + v) := hdiag.mul hGo
  have hsub : piLat s ((2 * l : ℕ) : ℤ) ⊆ latOf G' := by
    intro x hx
    have hx' : (fun i => piPow (-(l : ℤ)) * x i) ∈ piLat s l := by
      refine mem_piLat.2 fun i t ht => ?_
      rw [coeffL_piPow_mul]; exact mem_piLat.1 hx i _ (by push_cast; omega)
    obtain ⟨w, hw, hwe⟩ := hW.1 hx'
    refine ⟨w, hw, ?_⟩
    rw [hG', ← mulVec_mulVec, ← hwe]
    funext i
    rw [mulVec_diagonal, ← mul_assoc, piPow_mul, add_neg_cancel, piPow_zero, one_mul]
  have hrank := rank_truncMat_win hGint hG'o (2 * l) hsub
  have hrange : winImg l (latOf G) = LinearMap.range (mulVecRight (truncMat (2 * l) G')) := by
    have key : ∀ w : Fin s → Laur D, (∀ i, IsIntL (w i)) →
        winVec l (G *ᵥ w) = truncMat (2 * l) G' *ᵥ truncVec (2 * l) w := by
      intro w hw
      rw [← truncVec_mulVec hGint hw, winVec, hG', ← mulVec_mulVec]
      congr 1
      funext i
      rw [mulVec_diagonal]
    ext z
    rw [mem_winImg (isRClosed_latOf G), LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨truncVec (2 * l) w, by rw [mulVecRight_apply, key w hw]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨h1, h2⟩ := winVec_winLift l u
      have hw : ∀ i, IsIntL (piPow l * winLift l u i) := by
        have := mem_piLat_iff_int.1 h2
        simpa only [neg_neg] using this
      refine ⟨_, ⟨_, hw, rfl⟩, ?_⟩
      rw [mulVecRight_apply, key _ hw]
      exact congrArg _ h1
  rw [hrange]
  have : (rightRank (truncMat (2 * l) G') : ℤ) =
      finrank Dᵐᵒᵖ (LinearMap.range (mulVecRight (truncMat (2 * l) G'))) := rfl
  push_cast at hrank
  linarith

/-- A lattice has a volume. -/
theorem IsLattice.exists_hasVol {V : Set (Fin s → Laur D)} (hV : IsLattice V) :
    ∃ v, HasVol V v := by
  obtain ⟨G, hG, rfl⟩ := hV
  obtain ⟨d, hd⟩ := exists_isOrdDet hG
  exact ⟨d, G, hG, rfl, hd⟩

variable {ι : Type*}

/-- A **feasible pair** for incidences `A_f`: lattices `V`, `R` with `A_f V ⊆ R` for all `f`. -/
def IsFeasPair (A : ι → Matrix (Fin s) (Fin s) (Laur D)) (V R : Set (Fin s → Laur D)) : Prop :=
  IsLattice V ∧ IsLattice R ∧ ∀ f, ∀ x ∈ V, A f *ᵥ x ∈ R

/-- The maps `F̂_f = truncMat (2l) F_f` induced on `E_l`. -/
noncomputable def winMaps (l : ℕ) (A : ι → Matrix (Fin s) (Fin s) (Laur D)) :
    ι → Win D s l →ₗ[Dᵐᵒᵖ] Win D s l :=
  fun f => mulVecRight (truncMat (2 * l) (A f))

/-- `W`: the image of the initial lattice `Σ₁𝒪^s` in `E_l`. -/
noncomputable def winInit (l : ℕ) (S : Matrix (Fin s) (Fin s) (Laur D)) :
    Submodule Dᵐᵒᵖ (Win D s l) :=
  winImg l (latOf S)

/-- The objective `d(X) - dim W`. -/
noncomputable def winObj (l : ℕ) (A : ι → Matrix (Fin s) (Fin s) (Laur D))
    (S : Matrix (Fin s) (Fin s) (Laur D)) (X : Submodule Dᵐᵒᵖ (Win D s l)) : ℤ :=
  defectL (quotMaps (winMaps l A) (winInit l S)) X - finrank Dᵐᵒᵖ (winInit l S)

/-- The integral diagonal `π I`. -/
theorem isIntMat_piDiag : IsIntMat (diagonal fun _ : Fin s => (piPow 1 : Laur D)) := by
  simpa using isIntMat_piPow_diag (D := D) (s := s) 1

/-- **The maps `F̂_f` commute with the shift.** -/
theorem winMaps_comm {l : ℕ} {A : ι → Matrix (Fin s) (Fin s) (Laur D)}
    (hA : ∀ f, IsIntMat (A f)) (f : ι) :
    (winMaps l A f) ∘ₗ mulVecRight (winShift s l) =
      mulVecRight (winShift s l) ∘ₗ winMaps l A f := by
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, mulVecRight_apply, winMaps, winShift, mulVec_mulVec]
  rw [← truncMat_mul (hA f) isIntMat_piDiag, ← truncMat_mul isIntMat_piDiag (hA f)]
  congr 2
  exact Matrix.ext fun i j => by rw [mul_diagonal, diagonal_mul, piPow_comm]

/-- **The least pair in the specified range.** With `X` the smallest maximizer of `d` for the maps
`C_f : E_l → E_l → E_l/W` and `Y = W + ∑_f F̂_f X`, the inverse images `V`, `R` of `X`, `Y` form the
least maximizing pair in the specified range with `Σ₁𝒪^s ⊆ R`, and their objective is
`d(X) - dim W`.
-/
theorem finiteRange_least {D : Type} [DivisionRing D] {s : ℕ}
    (A : ι → Matrix (Fin s) (Fin s) (Laur D)) (hA : ∀ f, IsIntMat (A f))
    (S : Matrix (Fin s) (Fin s) (Laur D)) (l : ℕ) (hS : latOf S ⊆ piLat s (-l))
    (X : Submodule Dᵐᵒᵖ (Win D s l)) (hX : IsSmallestMax (quotMaps (winMaps l A) (winInit l S)) X) :
    IsFeasPair A (winPre l X) (winPre l (leastTarget (winMaps l A) (winInit l S) X)) ∧
    IsWin l (winPre l X) ∧ IsWin l (winPre l (leastTarget (winMaps l A) (winInit l S) X)) ∧
    latOf S ⊆ winPre l (leastTarget (winMaps l A) (winInit l S) X) ∧
    (∃ vV vR, HasVol (winPre l X) vV ∧
      HasVol (winPre l (leastTarget (winMaps l A) (winInit l S) X)) vR ∧
      vR - vV = winObj l A S X) ∧
    ∀ (V₁ R₁ : Set (Fin s → Laur D)) (vV vR : ℤ), IsFeasPair A V₁ R₁ → IsWin l V₁ → IsWin l R₁ →
      latOf S ⊆ R₁ → HasVol V₁ vV → HasVol R₁ vR → vR - vV ≤ winObj l A S X ∧
      (vR - vV = winObj l A S X → winPre l X ⊆ V₁ ∧
        winPre l (leastTarget (winMaps l A) (winInit l S) X) ⊆ R₁) := by
  set W := winInit l S
  set Y := leastTarget (winMaps l A) W X
  have hW : W.map (mulVecRight (winShift s l)) ≤ W := shiftStable_winImg (isRClosed_latOf S) hS
  obtain ⟨hstab, hYstab, hWY, hFY, hval, hopt⟩ :=
    window_opt (winMaps l A) (mulVecRight (winShift s l)) (winMaps_comm hA) W hW X hX
  have hobj : winObj l A S X = (finrank Dᵐᵒᵖ X : ℤ) - finrank Dᵐᵒᵖ Y := by
    simp only [winObj]; exact hval.symm
  have hVc := isRClosed_winPre hstab
  have hRc := isRClosed_winPre (X := Y) hYstab
  have hVl := isLattice_of_isWin hVc (isWin_winPre X)
  have hRl := isLattice_of_isWin hRc (isWin_winPre Y)
  have hdim : ∀ {V : Set (Fin s → Laur D)} {v : ℤ}, IsWin l V → HasVol V v →
      (finrank Dᵐᵒᵖ (winImg l V) : ℤ) = l * s - v := fun hw hv => finrank_winImg hw hv
  refine ⟨⟨hVl, hRl, fun f x hx => mulVec_mem_winPre (hA f) (hFY f) hx⟩, isWin_winPre X,
    isWin_winPre Y, fun x hx => ⟨hS hx, hWY (Submodule.subset_span ⟨x, hx, rfl⟩)⟩, ?_, ?_⟩
  · obtain ⟨vV, hvV⟩ := hVl.exists_hasVol
    obtain ⟨vR, hvR⟩ := hRl.exists_hasVol
    have h1 := hdim (isWin_winPre X) hvV
    have h2 := hdim (isWin_winPre Y) hvR
    rw [winImg_winPre] at h1 h2
    exact ⟨vV, vR, hvV, hvR, by omega⟩
  · intro V₁ R₁ vV vR hfeas hV₁ hR₁ hSR hvV hvR
    have hV₁c := isRClosed_of_isLattice hfeas.1
    have hR₁c := isRClosed_of_isLattice hfeas.2.1
    have h1 := hdim hV₁ hvV
    have h2 := hdim hR₁ hvR
    obtain ⟨hle, heq⟩ := hopt (winImg l V₁) (winImg l R₁) (Submodule.span_mono (Set.image_mono hSR))
      fun f => winImg_map_le (hA f) hV₁c hV₁.2 (hfeas.2.2 f)
    refine ⟨by linarith, fun he => ?_⟩
    obtain ⟨hXX, hYY⟩ := heq (by linarith)
    exact ⟨(winPre_mono hXX).trans (winPre_winImg hV₁c hV₁).subset,
      (winPre_mono hYY).trans (winPre_winImg hR₁c hR₁).subset⟩

end Counting
