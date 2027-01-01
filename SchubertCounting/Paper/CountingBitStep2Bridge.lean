module

public import SchubertCounting.Paper.CountingBitStep2Update
public import SchubertCounting.Paper.CountingPreserve2Uni

/-! # Output preservation from the square test of Proposition 7.40

* `outputPreservation_of_squareTest`: a tuple `T` passing the square test of Proposition 7.40
  at size `h > 0` with `s ≥ 1`, where `𝔅_F` is free over `𝔅` on elements commuting with `𝔅`,
  satisfies `OutputPreservation` by Proposition 7.48 (`preservation_outOrders_at`).
* `outputPreservation_uni`: the same for the tuple of Construction 7.36 under the hypotheses of
  Proposition 7.40 (`squareTest_uni_at`).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

section General

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {m n : ℕ}
  {D₀ : Type*} [DivisionRing D₀]

/-- **Proposition 7.48 gives `OutputPreservation`.** If `𝔅_F` is free over `𝔅` on
elements commuting with `𝔅` and `T` passes the square test of Proposition 7.40 for the size
bound `s ≥ 1` at size `H > 0`, then `T` satisfies the conclusion of Proposition 7.48. -/
theorem outputPreservation_of_squareTest {e₀ : D →+* D₀} (hc : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} {s H : ℕ} (hT : SquareTest e₀ T s H) (hs : 1 ≤ s)
    (hH : 0 < H) : OutputPreservation D T s H := by
  refine ⟨hT.size_pos hs hH, fun {_} hp S hS {_} ha has A hA => ?_⟩
  have h := fun ηr ηc => preservation_outOrders_at hc hT hH hp S hS A ha has hA ηr ηc
  exact ⟨(h 0 0).1, (h 0 0).2.1, fun ηr ηc =>
    ⟨(h ηr ηc).2.2.1, (h ηr ηc).2.2.1.trans (h ηr ηc).2.2.2.1, (h ηr ηc).2.2.2.2⟩⟩

end General

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}

variable {E : Type} {E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **Proposition 7.48 at the tuple of Construction 7.36.** Under the hypotheses of
`UniSquareData.full_square_test`, with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`, the
tuple `T` of Construction 7.36 satisfies `OutputPreservation` at every positive size `h`
divisible by `h_*`. -/
theorem outputPreservation_uni (U : UniSquareData K F L M s l)
    [FiniteDimensional (Subring.center E) E] [FiniteDimensional (Subring.center E₀) E₀]
    (hs : 0 < s) (e₀ : E →+* E₀) (hc : HasCentralBasis e₀) (g : E₀ →+* E₂)
    (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin U.d → E =>
      ∑ j, algebraMap M E₂ (U.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂)
    (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (UniSquareData.frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {h : ℕ}
    (hh : 0 < h) (hdiv : U.size ∣ h) : OutputPreservation E U.tuple s h :=
  outputPreservation_of_squareTest hc (squareTest_uni_at U hs e₀ g hg he hb ρ hρM hρ hρg hh hdiv)
    hs hh

end

end Counting.BitStep
