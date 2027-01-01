module

public import SchubertCounting.Paper.CountingDigitsInvariance

/-!
# The window problem in the quotient

The finite core of the theorem on least maximizing pairs in a finite range. Let `E` (for lattices,
`E_l = π^{-l}𝒪^s/π^l𝒪^s`) be a
finite-dimensional space over a division ring with an endomorphism `N` (the shift, induced by
`π`), `F̂_f` endomorphisms commuting with `N` (induced by the incidences), and `W` an `N`-stable
subspace (the image of the initial lattice). The maps are
`C_f = (E → E/W) ∘ F̂_f` (`quotMaps`). Let `X` be the smallest maximizer of
`d(X) = dim X - dim C(X)` and `Y = W + ∑_f F̂_f X` (`leastTarget`).

`window_opt`: `X` and `Y` are `N`-stable (by intertwining: an endomorphism commuting with the maps
preserves the smallest maximizer), `(X, Y)` is feasible (`W ⊆ Y`,
`F̂_f X ⊆ Y`), `dim X - dim Y = d(X) - dim W`, and every feasible pair `(X₁, Y₁)` has
`dim X₁ - dim Y₁ ≤ dim X - dim Y`, with `X ⊆ X₁`, `Y ⊆ Y₁` in case of equality. Through the
correspondence of lattices in the window with `N`-stable subspaces (volume `ls - dim`), this is the
first assertion of the theorem on least maximizing pairs in a finite range.
-/

@[expose] public section

namespace Counting

open Module

variable {K : Type*} [DivisionRing K] {E : Type*} [AddCommGroup E] [Module K E] {ι : Type*}

/-- **The quotient maps** `C_f : E → E → E/W`, the map `F̂_f` followed by the quotient map. -/
def quotMaps (Fh : ι → E →ₗ[K] E) (W : Submodule K E) : ι → E →ₗ[K] E ⧸ W :=
  fun f => W.mkQ ∘ₗ Fh f

/-- The least target of a source `X`: `W + ∑_f F̂_f X`. -/
def leastTarget (Fh : ι → E →ₗ[K] E) (W X : Submodule K E) : Submodule K E :=
  W ⊔ imgSumL Fh X

/-- `C(X)` for the quotient maps is the image of `∑_f F̂_f X` in `E/W`. -/
theorem imgSumL_quotMaps (Fh : ι → E →ₗ[K] E) (W X : Submodule K E) :
    imgSumL (quotMaps Fh W) X = (imgSumL Fh X).map W.mkQ := by
  simp only [imgSumL, quotMaps, Submodule.map_comp, Submodule.map_iSup]

variable [FiniteDimensional K E]

/-- `dim (W + ∑_f F̂_f X) = dim W + dim C(X)`. -/
theorem finrank_leastTarget (Fh : ι → E →ₗ[K] E) (W X : Submodule K E) :
    (finrank K (leastTarget Fh W X) : ℤ) =
      finrank K W + finrank K (imgSumL (quotMaps Fh W) X) := by
  have h := finrank_map_add_inf_ker W.mkQ (leastTarget Fh W X)
  rw [Submodule.ker_mkQ, inf_eq_right.mpr le_sup_left, leastTarget, Submodule.map_sup,
    Submodule.mkQ_map_self, bot_sup_eq, ← imgSumL_quotMaps] at h
  rw [leastTarget]
  omega

/-- **The window problem in the quotient** (the least maximizing pair in a finite range, first
assertion, on `E_l`). -/
theorem window_opt (Fh : ι → E →ₗ[K] E) (N : E →ₗ[K] E) (hN : ∀ f, (Fh f) ∘ₗ N = N ∘ₗ Fh f)
    (W : Submodule K E) (hW : W.map N ≤ W) (X : Submodule K E)
    (hX : IsSmallestMax (quotMaps Fh W) X) :
    X.map N ≤ X ∧ (leastTarget Fh W X).map N ≤ leastTarget Fh W X ∧
    W ≤ leastTarget Fh W X ∧ (∀ f, X.map (Fh f) ≤ leastTarget Fh W X) ∧
    (finrank K X : ℤ) - finrank K (leastTarget Fh W X) =
      defectL (quotMaps Fh W) X - finrank K W ∧
    ∀ X₁ Y₁ : Submodule K E, W ≤ Y₁ → (∀ f, X₁.map (Fh f) ≤ Y₁) →
      (finrank K X₁ : ℤ) - finrank K Y₁ ≤ (finrank K X : ℤ) - finrank K (leastTarget Fh W X) ∧
      ((finrank K X₁ : ℤ) - finrank K Y₁ = (finrank K X : ℤ) - finrank K (leastTarget Fh W X) →
        X ≤ X₁ ∧ leastTarget Fh W X ≤ Y₁) := by
  have hstab : X.map N ≤ X := by
    refine hX.map_le N (W.mapQ W N fun x hx => hW ⟨x, hx, rfl⟩) fun f => ?_
    ext x
    simp only [quotMaps, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [← LinearMap.comp_apply (Fh f) N, hN f, LinearMap.comp_apply]
  have hval : (finrank K X : ℤ) - finrank K (leastTarget Fh W X) =
      defectL (quotMaps Fh W) X - finrank K W := by
    rw [finrank_leastTarget, defectL]; ring
  refine ⟨hstab, ?_, le_sup_left, fun f => ?_, hval, fun X₁ Y₁ hWY hFY => ?_⟩
  · rw [leastTarget, Submodule.map_sup, ← imgSumL_map Fh N N hN]
    exact sup_le (hW.trans le_sup_left) ((imgSumL_mono Fh hstab).trans le_sup_right)
  · exact (le_iSup (fun f => X.map (Fh f)) f).trans le_sup_right
  · have hY₁ : leastTarget Fh W X₁ ≤ Y₁ := sup_le hWY (iSup_le hFY)
    have h1 := Submodule.finrank_mono hY₁
    have h2 := finrank_leastTarget Fh W X₁
    have h3 := hX.1 X₁
    simp only [defectL] at h3 hval
    refine ⟨by omega, fun heq => ?_⟩
    have hd : defectL (quotMaps Fh W) X₁ = defectL (quotMaps Fh W) X := by
      simp only [defectL]; omega
    have hXX := hX.2 X₁ hd
    exact ⟨hXX, (sup_le_sup_left (imgSumL_mono Fh hXX) W).trans hY₁⟩

end Counting
