module

public import SchubertCounting.Paper.CountingProbePairBlocksOrders
public import SchubertCounting.Paper.CountingBitStep3Recover

/-! # Lemma 8.29, second comparison: `A_α(S_X, 𝖸)` against `A_α(S_X, S_Y)`

Take `𝔅 = K` and `𝖦 = 𝖸`. Fixing `S_X` in (8.28) gives the pencil `N = fixedXPencil C α S_X`
of size `pt` over `K(π)` in the `m_G` variables of `𝖸`. If `pt` is at most the size bound of
`T_Y`, Proposition 7.40 shows that `N(𝖸)` is invertible iff `N(T_Y)` is, and by Lemma 8.16
this is equivalent to the invertibility of `N(S_Y)` (`probe_second`). In the invertible case
Proposition 7.48 with `η_r = e_{(r,i)}^T`, `η_c = e_{(c,j)}` and (8.1) give equal minimum entry
orders for the blocks in row `(r, i)` and column `(c, j)` of `N(𝖸)⁻¹` and `N(S_Y)⁻¹`; taking the
minimum over the `p²` pairs `(i, j)` gives `second_blocks`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep

noncomputable section

private theorem mapL_piSingle {S S' : Type*} [DivisionRing S] [DivisionRing S']
    (f : S →+* S') {a : ℕ} (u : Fin a) :
    (fun i => mapL f ((Pi.single u (1 : Laur S) : Fin a → Laur S) i)) = Pi.single u 1 := by
  funext i
  by_cases h : i = u
  · subst h
    simp
  · simp [h]

variable {K : Type} [Field K]

/-- The generic output for `η_r = e_u^T` and `η_c = e_v` is the output of `A(𝖦)` for the same
coordinate vectors over `𝔅(𝖦)((π))`. -/
theorem genOut_single {D : Type} [DivisionRing D] {m a : ℕ}
    (N : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (h : ℕ) (u v : Fin a) :
    genOut N h (Pi.single u 1) (Pi.single v 1) =
      outMat (genEval N h) (Pi.single u 1) (Pi.single v 1) := by
  unfold genOut
  rw [mapL_piSingle, mapL_piSingle]

/-- **Lemma 8.29, second comparison, for one pencil.** Let `T_Y` satisfy the hypotheses of §7.3
for `𝔅 = K` with size bound `s'` at the generic size `h > 0`, and let `N` be a pencil of size
`1 ≤ a ≤ s'` over `K(π)`. Then `N(𝖸)` is invertible iff `N(S_Y)` is, for the probe tuple `S_Y`
of `T_Y`, and in that case the outputs for coordinate vectors have equal minimum entry orders
(Propositions 7.40, 7.48 and Lemma 8.16). -/
theorem probe_second {mG nY s' a h : ℕ} {TY : Fin mG → Matrix (Fin nY) (Fin nY) K}
    (eY : Fin nY) (hF : SquareFit K TY s' h) (hh : 0 < h)
    (N : Option (Fin mG) → Matrix (Fin a) (Fin a) (Laur K)) (ha1 : 1 ≤ a) (ha : a ≤ s') :
    (IsUnit (genEval N h) ↔ IsUnit (tensMat N (optLetter (probeTuple TY eY)))) ∧
      (IsUnit (genEval N h) → ∀ u v : Fin a,
        minOrd (outMat (genEval N h) (Pi.single u 1) (Pi.single v 1)) =
          minOrd (outMat (tensMat N (optLetter (probeTuple TY eY))) (Pi.single u 1)
            (Pi.single v 1))) := by
  have hP := hF.outputPreservation (ha1.trans ha) hh
  refine ⟨⟨fun hA => (probe_orders (e := eY) hP ha1 ha hA).2.1, fun hS => ?_⟩, fun hA u v => ?_⟩
  · exact (hF.isUnit_generic_iff hh N ha).mpr ((probe_isUnit_iff N TY eY).mp hS)
  · have h1 := ((probe_orders (e := eY) hP ha1 ha hA).2.2 (Pi.single u 1) (Pi.single v 1)).2.1
    rw [genOut_single] at h1
    exact h1

/-- **Lemma 8.29, second comparison.** Let `T_Y` satisfy the hypotheses of §7.3 for `𝔅 = K`
with a size bound `s' ≥ pt` at the generic size `h > 0`, and let `S_Y` be its probe tuple. Then
`A_α(S_X, 𝖸)` is invertible iff `A_α(S_X, S_Y)` is, and in that case, for every `r, c ≤ t`, the
blocks `A_α(S_X, 𝖸)⁻¹_{r,c}` and `A_α(S_X, S_Y)⁻¹_{r,c}` have the same minimum entry order,
possibly `+∞`. -/
theorem second_blocks {mF mG p nY s' t h : ℕ} {TY : Fin mG → Matrix (Fin nY) (Fin nY) K}
    (eY : Fin nY) (hF : SquareFit K TY s' h) (hh : 0 < h) (ht : 1 ≤ t) (hp : 1 ≤ p)
    (hts : t * p ≤ s') (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K) :
    (IsUnit (midPencil C α SX h) ↔ IsUnit (pairPencil C α SX (probeTuple TY eY))) ∧
      (IsUnit (midPencil C α SX h) → ∀ r c : Fin t,
        ScalarBlocks.blockMinOrder (Ring.inverse (midPencil C α SX h)) r c =
          ScalarBlocks.blockMinOrder
            (Ring.inverse (pairPencil C α SX (probeTuple TY eY))) r c) := by
  obtain ⟨hU, hO⟩ := probe_second eY hF hh (fixedXPencil C α SX)
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hts
  unfold midPencil pairPencil
  rw [isUnit_submatrix_iff, isUnit_submatrix_iff]
  refine ⟨hU, fun hA r c => ?_⟩
  rw [inverse_submatrix_equiv, inverse_submatrix_equiv, blockMinOrder_pairIndex,
    blockMinOrder_pairIndex]
  refine Finset.inf_congr rfl fun ij _ => ?_
  have h1 := hO hA (finProdFinEquiv (r, ij.1)) (finProdFinEquiv (c, ij.2))
  rwa [minOrd_outMat_single, minOrd_outMat_single] at h1

end

end Counting.ProbePair
