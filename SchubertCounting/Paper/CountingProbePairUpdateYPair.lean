module

public import SchubertCounting.Paper.CountingProbePairUpdateYMain
public import SchubertCounting.Paper.CountingProbePairRunIter

/-! # Proposition 8.35 for the exponents of `𝖸`

`A_α(S_X, S_Y)` is the pencil `N = A_α(S_X, ·)` of size `pt` (`fixedXPencil`) evaluated at
`S_Y`, and the `(r, c)` block of its inverse is the array of `N(S_Y)⁻¹` in rows `(r, i)` and
columns `(c, j)` (`pqBlock_pairPencil`). By (8.3) the bit change of `π^d N` is
`π^{d+ε_0} A_{α'}(S_X, ·)` (`bitPencil_fixedX`), so `y_update` applies with the hypotheses of
§7.3 for `T_Y` (Propositions 7.40, 7.48 and Lemma 8.3 for pencils of size `pt ≤ s'`).

* `two_list_update_y`: Proposition 8.35 for the exponents of `𝖸`.
* `yUpdates_of`: the same in the form `YUpdates` used in the proof of Theorem 6.12.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {mF mG nY p t s h : ℕ}

/-- **Proposition 8.35 for the exponents of `𝖸`.** Let `T_Y` satisfy the hypotheses of §7.3 for
`𝔅 = K` with size bound `s ≥ pt ≥ 1` at the generic size `h > 0`, let `S_Y` be its probe tuple
and let `b ≥ pt`, `k > 3b`. If `A_α(S_X, S_Y)` is invertible and `T` is a table with `k`
coefficients of the block `A_α(S_X, S_Y)⁻¹_{r,c}` (in particular the block is nonzero, of
minimum entry order `d = T.ord`, and (8.36) holds), then for the exponents
`α'_{m_F+j} = α_{m_F+j} + ε_j - ε_0`: `A_{α'}(S_X, S_Y)` is invertible, the coefficient systems
of (8.24) formed from `T` are consistent, and every solution gives a table with `k - 3b`
coefficients of `A_{α'}(S_X, S_Y)⁻¹_{r,c}` (so this block is nonzero) whose minimum entry order
`d'` satisfies `|d' - d - ε_0| ≤ pt ≤ b`. -/
theorem two_list_update_y {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY)
    (hF : SquareFit K TY s h) (hh : 0 < h) (htp : 1 ≤ t * p) (hts : t * p ≤ s)
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α : Fin mF ⊕ Fin mG → ℤ)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (ε : Option (Fin mG) → Bool) (r c : Fin t)
    {b k : ℕ} (hb : t * p ≤ b) (hk : 3 * b < k) {T : PTable K (Fin p × Fin ((mG + 2) * nY))}
    (hU : IsUnit (pairPencil C α SX (probeTuple TY eY)))
    (hT : IsTable k T (pqBlock (Ring.inverse (pairPencil C α SX (probeTuple TY eY))) r c)) :
    IsUnit (pairPencil C (yExp α ε) SX (probeTuple TY eY)) ∧
      (∃ sol, YSolves (probeTuple TY eY) eY b ε T sol) ∧
      ∀ sol, YSolves (probeTuple TY eY) eY b ε T sol →
        IsTable (k - 3 * b) (yStepWith b eY ε T sol)
          (pqBlock (Ring.inverse (pairPencil C (yExp α ε) SX (probeTuple TY eY))) r c) ∧
        |(yStepWith b eY ε T sol).ord - T.ord - (ε none).toNat| ≤ t * p := by
  have hP := hF.outputPreservation (htp.trans hts) hh
  have hBit := hF.bitBound hh htp hts
  have hA : IsUnit (genEval (fixedXPencil C α SX) h) :=
    (hF.isUnit_generic_iff hh _ hts).mpr ((probe_isUnit_iff _ TY eY).mp
      ((isUnit_submatrix_iff (pairIndex t p _) _).mp hU))
  rw [pqBlock_pairPencil] at hT
  have hA' := bitPencil_fixedX C α (yExp α ε) SX T.ord ε (fun _ => rfl) fun j => by
    simp only [yExp, Sum.elim_inr]
    omega
  obtain ⟨hA'u, hex, hall⟩ := y_update hP hBit htp hts hA ε _ _ hb hk hT hA'
  refine ⟨?_, hex, fun sol hsol => ?_⟩
  · rw [pairPencil, isUnit_submatrix_iff]
    exact (probe_orders (e := eY) hP htp hts hA'u).2.1
  · rw [pqBlock_pairPencil]
    exact hall sol hsol

/-- **Proposition 8.35 for the exponents of `𝖸`, in the form used in the proof of Theorem 6.12**
(`YUpdates`), for `T_Y` satisfying the hypotheses of §7.3 with size bound `s ≥ pt ≥ 1` at the
generic size `h > 0`, `S_Y` its probe tuple and `b ≥ pt`. -/
theorem yUpdates_of {nX : ℕ} {TY : Fin mG → Matrix (Fin nY) (Fin nY) K} (eY : Fin nY)
    (hF : SquareFit K TY s h) (hh : 0 < h) (htp : 1 ≤ t * ((mF + 2) * nX))
    (hts : t * ((mF + 2) * nX) ≤ s) (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin ((mF + 2) * nX)) (Fin ((mF + 2) * nX)) K) {b : ℕ}
    (hb : t * ((mF + 2) * nX) ≤ b) : YUpdates C SX (probeTuple TY eY) eY b :=
  fun α ε r c _ _ hU hk hT =>
    let H := two_list_update_y eY hF hh htp hts C α SX ε r c hb hk hU hT
    ⟨H.1, H.2.1, fun sol hsol => (H.2.2 sol hsol).1⟩

end

end Counting.ProbePair
