module

public import SchubertCounting.Paper.CountingDigitsNakayama
public import SchubertCounting.Paper.CountingDigitsInteriorEnlarge
public import SchubertCounting.Paper.CountingDigitsInteriorBound

/-!
# The interior criterion

If the interior condition `π^{l-1}𝒪^s ⊆ V, R ⊆ π^{1-l}𝒪^s` holds, then `V, R` are the
unrestricted least maximizing pair containing the specified initial columns.

* `IsInterior l V`: the interior condition for one lattice, `π^{l-1}𝒪^s ⊆ V ⊆ π^{1-l}𝒪^s`;
* `interior_least`: from optimality and leastness in the range together with the interior condition,
  unrestricted optimality (enlargement, the rank formula for the reduced pencil and the volume
  bound) and unrestricted leastness (sum and intersection, then Nakayama);
* `finiteRange_interior`: **the interior criterion**, for the computed pair.

Any maximizing pair `(V₁, R₁)` with `Σ₁𝒪^s ⊆ R₁` is compared with `(V, R)` directly, first
intersecting it with `(V, R)`, so the existence of a least pair is not used.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

/-- **The interior condition** for one lattice: `π^{l-1}𝒪^s ⊆ V ⊆ π^{1-l}𝒪^s`. -/
def IsInterior {D : Type*} [DivisionRing D] {s : ℕ} (l : ℕ) (V : Set (Fin s → Laur D)) : Prop :=
  piLat s ((l : ℤ) - 1) ⊆ V ∧ V ⊆ piLat s (1 - l)

variable {k : Type} [Field k] {r s : ℕ} {ι : Type} [Fintype ι]

/-- **The interior criterion for a pair.** Let `(V, R)` be feasible with `Σ₁𝒪^s ⊆ R`, optimal and
least among the pairs in the range `π^{±l}𝒪^s` containing the initial columns, and satisfying the
interior condition. Then `(V, R)` is optimal among all feasible pairs, and it is contained in every
maximizing pair `(V₁, R₁)` with `Σ₁𝒪^s ⊆ R₁`. -/
theorem interior_least (hS : SecondRank) [Fintype k]
    {A : ι → Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    {S : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    {l : ℕ} {V R : Set (Fin s → Laur (SkewD k r))} {vV vR : ℤ} (hVR : IsFeasPair A V R)
    (hVv : HasVol V vV) (hRv : HasVol R vR) (hwV : IsWin l V) (hwR : IsWin l R)
    (hSR : latOf S ⊆ R)
    (hopt : ∀ (V₁ R₁ : Set (Fin s → Laur (SkewD k r))) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ →
      IsWin l V₁ → IsWin l R₁ → latOf S ⊆ R₁ → HasVol V₁ vV₁ → HasVol R₁ vR₁ →
      vR₁ - vV₁ ≤ vR - vV ∧ (vR₁ - vV₁ = vR - vV → V ⊆ V₁ ∧ R ⊆ R₁))
    (hiV : IsInterior l V) (hiR : IsInterior l R) :
    (∀ (V₁ R₁ : Set (Fin s → Laur (SkewD k r))) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ →
      HasVol V₁ vV₁ → HasVol R₁ vR₁ → vR₁ - vV₁ ≤ vR - vV) ∧
    ∀ (V₁ R₁ : Set (Fin s → Laur (SkewD k r))) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ →
      latOf S ⊆ R₁ → HasVol V₁ vV₁ → HasVol R₁ vR₁ → vR₁ - vV₁ = vR - vV → V ⊆ V₁ ∧ R ⊆ R₁ := by
  -- unrestricted optimality
  obtain ⟨GV, -, hV, -⟩ := id hVv
  obtain ⟨GR, hGR, hR, -⟩ := id hRv
  obtain ⟨GRi, hRi⟩ := hGR.exists_left_inv
  have hdef := defect_nonpos_interior hVR hVv hRv hwV hwR hSR hiV.2 hiR.2
    (fun V₁ R₁ vV₁ vR₁ h1 h2 h3 h4 h5 h6 => (hopt V₁ R₁ vV₁ vR₁ h1 h2 h3 h4 h5 h6).1) hV hR hRi
  have gopt : ∀ (V₁ R₁ : Set (Fin s → Laur (SkewD k r))) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ →
      HasVol V₁ vV₁ → HasVol R₁ vR₁ → vR₁ - vV₁ ≤ vR - vV := fun V₁ R₁ vV₁ vR₁ h₁ hV₁ hR₁ =>
    opt_of_defect_nonpos hS hVR hVv hRv hV hR hRi hdef h₁ hV₁ hR₁
  refine ⟨gopt, fun V₁ R₁ vV₁ vR₁ h₁ hS₁ hV₁ hR₁ e₁ => ?_⟩
  -- intersect with `(V, R)`, then add `(πV, πR)`
  obtain ⟨-, fI, vI, wI, hvI, hwI, eI⟩ := opt_latSum_inter gopt h₁ hVR hV₁ hR₁ hVv hRv e₁ rfl
  have eP : (vR + s * 1) - (vV + s * 1) = vR - vV := by ring
  obtain ⟨⟨fS, vS, wS, hvS, hwS, eS⟩, -⟩ := opt_latSum_inter gopt fI (hVR.piImg 1) hvI hwI
    (hVv.piImg 1) (hRv.piImg 1) eI eP
  have hVc := isRClosed_of_isLattice hVv.isLattice
  have hRc := isRClosed_of_isLattice hRv.isLattice
  have hIc := isRClosed_of_isLattice hvI.isLattice
  have hJc := isRClosed_of_isLattice hwI.isLattice
  -- the sum lies in the range
  have hwin : ∀ (U U₁ : Set (Fin s → Laur (SkewD k r))), IsRClosed U → IsRClosed (U₁ ∩ U) →
      IsWin l U → IsInterior l U → IsWin l (latSum (U₁ ∩ U) (piImg 1 U)) := by
    intro U U₁ hU hI hw hi
    refine ⟨fun x hx => ⟨0, hI.1, x, piLat_subset_piImg hi.1 hx, (zero_add x).symm⟩, ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact hw.2 (hU.2.1 _ hy.2 _ (piImg_subset hU zero_le_one hz))
  have hzero : (0 : Fin s → Laur (SkewD k r)) ∈ piImg 1 R :=
    ⟨0, hRc.1, Matrix.mulVec_zero _⟩
  obtain ⟨-, hle⟩ := hopt _ _ _ _ fS (hwin V V₁ hVc hIc hwV hiV) (hwin R R₁ hRc hJc hwR hiR)
    (fun x hx => ⟨x, ⟨hS₁ hx, hSR hx⟩, 0, hzero, (add_zero x).symm⟩) hvS hwS
  obtain ⟨hVs, hRs⟩ := hle eS
  -- Nakayama
  obtain ⟨lI, hlI⟩ := exists_isWin hvI.isLattice
  obtain ⟨lJ, hlJ⟩ := exists_isWin hwI.isLattice
  exact ⟨fun x hx => (subset_of_subset_latSum hIc hlI.1 hwV.2 hVs hx).1,
    fun x hx => (subset_of_subset_latSum hJc hlJ.1 hwR.2 hRs hx).1⟩

/-- **The interior criterion.** If the pair `V, R` computed from the smallest maximizing subspace
`X` satisfies the interior condition, it is optimal among all feasible pairs and is the least
maximizing pair with `Σ₁𝒪^s ⊆ R`. -/
theorem finiteRange_interior (hS : SecondRank) [Fintype k]
    (A : ι → Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (hA : ∀ f, IsIntMat (A f))
    (S : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (l : ℕ) (hSl : latOf S ⊆ piLat s (-l))
    (X : Submodule (SkewD k r)ᵐᵒᵖ (Win (SkewD k r) s l))
    (hX : IsSmallestMax (quotMaps (winMaps l A) (winInit l S)) X)
    (hiV : IsInterior l (winPre l X))
    (hiR : IsInterior l (winPre l (leastTarget (winMaps l A) (winInit l S) X))) :
    IsFeasPair A (winPre l X) (winPre l (leastTarget (winMaps l A) (winInit l S) X)) ∧
    latOf S ⊆ winPre l (leastTarget (winMaps l A) (winInit l S) X) ∧
    ∃ vV vR, HasVol (winPre l X) vV ∧
      HasVol (winPre l (leastTarget (winMaps l A) (winInit l S) X)) vR ∧
      vR - vV = winObj l A S X ∧
      (∀ (V₁ R₁ : Set (Fin s → Laur (SkewD k r))) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ →
        HasVol V₁ vV₁ → HasVol R₁ vR₁ → vR₁ - vV₁ ≤ vR - vV) ∧
      ∀ (V₁ R₁ : Set (Fin s → Laur (SkewD k r))) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ →
        latOf S ⊆ R₁ → HasVol V₁ vV₁ → HasVol R₁ vR₁ → vR₁ - vV₁ = vR - vV →
        winPre l X ⊆ V₁ ∧ winPre l (leastTarget (winMaps l A) (winInit l S) X) ⊆ R₁ := by
  obtain ⟨hf, hwV, hwR, hSR, ⟨vV, vR, hvV, hvR, hobj⟩, hopt⟩ :=
    finiteRange_least A hA S l hSl X hX
  refine ⟨hf, hSR, vV, vR, hvV, hvR, hobj, interior_least hS hf hvV hvR hwV hwR hSR
    (fun V₁ R₁ vV₁ vR₁ h1 h2 h3 h4 h5 h6 => ?_) hiV hiR⟩
  rw [hobj]
  exact hopt V₁ R₁ vV₁ vR₁ h1 h2 h3 h4 h5 h6

end Counting
