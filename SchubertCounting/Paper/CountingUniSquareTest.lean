module

public import SchubertCounting.Paper.CountingUniSquareFull
public import SchubertCounting.Paper.CountingUniSquareGeneric
public import SchubertCounting.Paper.CountingRectDivTest

/-! # The universal square test (Proposition 7.40)

For the choices `D` of Construction 7.36 with `m₀ = l + 1` letters and size bound `s`, an affine
pencil `A` of size `a ≤ s` over a division ring `𝔅` finite-dimensional over its center, and `h`
divisible by `h_*`, the following are equivalent: (i) `A` is generically invertible at size `h`;
(ii) `A(T)` is invertible; (iii) `A` has no dimension loss over `𝔅_F`.

The cycle is (i) ⇒ (iii) by Lemma 7.38 (`not_generic_of_loss`), (iii) ⇒ (ii) by
Proposition 7.16 (`rectDiv_test`) and `UniSquareData.tuple_of_rect`, and (ii) ⇒ (i) by block
repetition and the splitting argument (`generic_of_tuple`).
-/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}
  (D : UniSquareData K F L M s l)

variable {E E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **(iii) ⇒ (ii) of Proposition 7.40.** If `A` has no dimension loss over `E₀ = 𝔅_F`, then
`A(T)` is invertible over `𝔅`. -/
theorem tuple_of_noLoss [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (ha : a ≤ s)
    (hU : ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
      finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U)) :
    IsUnit (tensMat A (optLetter D.tuple)) := by
  have hbr : s * rectGap (l + 1) s < D.m + 1 := D.m_succ ▸ foldedCycle_large s (l + 1)
  have hbc : foldedInputCount s (l + 1) = D.m + 1 - rectGap (l + 1) s := by
    rw [D.m_succ]
    rfl
  have hγ : (l + 1 + 1) * (D.m + 1) + foldedInputCount s (l + 1) < orderOf D.γ := by
    have h := D.γ_order
    unfold foldedStretchLimit at h
    rw [D.m_succ, add_comm]
    exact h
  have hrect := (rectDiv_test (E := E₀) D.γ (Nat.succ_pos l) hs hbr hbc hγ
    (foldedHomCoeffs fun i => (A i).map e₀) ha).mpr fun U hlt => by
      unfold rectShrunk at hlt
      rw [imgSum_foldedHomCoeffs] at hlt
      exact (hU U).not_gt hlt
  exact D.tuple_of_rect hs e₀ g hg he hb ρ hρM hρ hρg A ha hrect

/-- **Proposition 7.40.** Let `T` be the tuple of Construction 7.36 (size `h_* = k d`) and `A`
an affine pencil of size `a ≤ s` over `𝔅 = E`, finite-dimensional over its center. Let
`E₀ = 𝔅_F` (finite-dimensional over its center) and `E₂ = 𝔅_{F^{(d_z)}}` with the inclusions
`e₀`, `g`, the basis condition `hb` and the Frobenius `ρ = id ⊗ Frob` of `E₂`. For every
positive `h` divisible by `h_*`: (i) `A` is generically invertible at size `h` iff (ii) `A(T)`
is invertible, and (ii) iff (iii) for every right subspace `U ⊆ 𝔅_F^a`,
`dim (∑_i A_i U) ≥ dim U`. -/
theorem full_square_test [FiniteDimensional (Subring.center E) E]
    [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (ha : a ≤ s) {h : ℕ} (hh : 0 < h)
    (hdiv : D.size ∣ h) :
    (IsUnit (sqGeneric A h) ↔ IsUnit (tensMat A (optLetter D.tuple))) ∧
      (IsUnit (tensMat A (optLetter D.tuple)) ↔ ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
        finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U)) := by
  have hNoLoss : IsUnit (sqGeneric A h) → ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
      finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U) := by
    intro hG U
    by_contra hlt
    exact not_generic_of_loss e₀ A U (lt_of_not_ge hlt) hh hG
  have hTuple := D.tuple_of_noLoss hs e₀ g hg he hb ρ hρM hρ hρg A ha
  have hGen : IsUnit (tensMat A (optLetter D.tuple)) → IsUnit (sqGeneric A h) := by
    intro hT
    obtain ⟨c, rfl⟩ := hdiv
    exact generic_of_tuple A D.tuple hT c
  exact ⟨⟨fun hG => hTuple (hNoLoss hG), hGen⟩, ⟨fun hT => hNoLoss (hGen hT), hTuple⟩⟩

end UniSquareData

end Counting
