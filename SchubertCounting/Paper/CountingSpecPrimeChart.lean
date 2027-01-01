module

public import SchubertCounting.Paper.CountingSpecAnchorGauss
public import SchubertCounting.Paper.CountingGaussTransferChart

/-! # The incidence morphism in anchor coordinates as a chart solution

In the proof of Lemma 5.22, `g = Ψ_𝒜(q,t)` is the unique solution of the incidence equation
(2.10) over `K(q,t)` with Deodhar parameters `q` and anchor entries `g_a = t_a`.

* `exists_chart_psiAnchor`: `g = L_F S L_G⁻¹` with `S` the free entries `Inc_𝒜(q)⁻¹ t`,
  `g_p = Ψ_𝒜(q,t)_p` at every lower triangular position and `g_a = t_a` at the anchors.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset GaussSeries BruhatIntervals.TypeA Incidence

noncomputable section

variable (K : Type*) [Field K] {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The Deodhar parameter `q_i` in `K(q,t)`. -/
abbrev qVar (i : Fin (numParams a a' z)) : FractionRing (MvPolynomial (ScalarGraphVar a a' z) K) :=
  algebraMap (MvPolynomial (ScalarGraphVar a a' z) K) _ (X (Sum.inl i))

/-- `g = Ψ_𝒜(q,t)` is a solution of (2.10) over `K(q,t)` with Deodhar parameters `q` and anchor
entries `t`, when `Inc_𝒜(q)` is invertible. -/
theorem exists_chart_psiAnchor (L : Label n (numParams a a' z))
    (hdet : ((incFrac K a a' z).submatrix (anchorRows z L) id).det ≠ 0) :
    ∃ (S : AllowedPos z → FractionRing (MvPolynomial (ScalarGraphVar a a' z) K))
      (g : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (ScalarGraphVar a a' z) K))),
      g = shearX a z (extendParams fun i : Fin (paramCount a z) =>
          qVar K (Fin.castAdd (paramCount a' z) i)) * supportedMatrix S *
        shearXInv a' z (extendParams fun j : Fin (paramCount a' z) =>
          qVar K (Fin.natAdd (paramCount a z) j)) ∧
      (∀ e : LowerPos n, g e.row e.col = psiAnchor K a a' z L e) ∧
      ∀ j, g (anchorRows z L j).row (anchorRows z L j).col = anchorVar j := by
  let φ := scalarIntegralGraphMap (F := K) a a' z
  let q (j : Fin (numParams a a' z)) := φ (MvPolynomial.X (Sum.inl j))
  let t (j : AllowedPos z) := φ (MvPolynomial.X (Sum.inr j))
  let M := (scalarGraphInc a a' z).map φ
  let A := M.submatrix (anchorRows z L) id
  let s := A⁻¹ *ᵥ t
  have hAn : A.det ≠ 0 := by
    have h := scalarGraphDen_map (K := K) L
    rw [scalarGraphDen, RingHom.map_det] at h
    change A.det = _ at h
    rw [h, ne_eq, map_eq_zero_iff _ inlFrac_injective]
    exact hdet
  have hq (j : Fin (numParams a a' z)) : q j = qVar K (a := a) (a' := a') (z := z) j := by
    change algebraMap (MvPolynomial (ScalarGraphVar a a' z) K) _
      ((MvPolynomial.X (Sum.inl j)).map (Int.castRingHom K)) = _
    rw [MvPolynomial.map_X]
  have ht (j : AllowedPos z) :
      t j = anchorVar (K := K) (σ := Fin (numParams a a' z)) j := by
    change algebraMap (MvPolynomial (ScalarGraphVar a a' z) K) _
      ((MvPolynomial.X (Sum.inr j)).map (Int.castRingHom K)) = _
    rw [MvPolynomial.map_X]
  let Xm := shearX a z (xPart (paramCount a z) q)
  let Yi := shearXInv a' z (yPart (paramCount a z) q)
  let g := Xm * supportedMatrix s * Yi
  have hM : M = paramMatrix a a' z q := by
    change ((formalMatZ a a' z).map (rename Sum.inl).toRingHom).map φ = _
    rw [formalMatZ, paramMatrix_map, paramMatrix_map]
    congr 1
    funext j
    simp [q, Function.comp_def]
  have hg (e : LowerPos n) : g e.row e.col = ((M * A⁻¹) *ᵥ t) e := by
    change (Xm * supportedMatrix s * Yi) e.row e.col = _
    rw [supportedMatrix_eq_spaceElem, mul_spaceElem_mul_eq, ← mulVec_mulVec, hM]
    rfl
  let dx := paramCount a z
  let dy := paramCount a' z
  have hxe : (extendParams fun i : Fin dx => qVar K (Fin.castAdd dy i)) = xPart dx q := by
    funext j
    by_cases hj : j < dx
    · have hdj : j < numParams a a' z := by dsimp [numParams, dx, dy] at *; omega
      simp [extendParams, xPart, hj, hdj, Fin.castAdd, hq]
      rfl
    · simp [extendParams, xPart, hj]
  have hye : (extendParams fun j : Fin dy => qVar K (Fin.natAdd dx j)) = yPart dx q := by
    funext j
    by_cases hj : j < dy
    · have hdj : dx + j < numParams a a' z := by dsimp [numParams, dx, dy] at *; omega
      simp [extendParams, yPart, hj, hdj, Fin.natAdd, hq]
      rfl
    · have hdj : ¬ dx + j < numParams a a' z := by dsimp [numParams, dx, dy] at *; omega
      simp [extendParams, yPart, hj, hdj]
  refine ⟨s, g, by rw [hxe, hye], fun e => ?_, fun j => ?_⟩
  · rw [hg, psiAnchor_eq]
    have hc := congrFun (scalar_graph_cramer φ (scalarGraphInc a a' z) (anchorRows z L)
      (fun f => MvPolynomial.X (Sum.inr f))) e
    exact hc
  · rw [hg, ← mulVec_mulVec]
    change (A *ᵥ (A⁻¹ *ᵥ t)) j = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAn), one_mulVec, ht]

end

end Counting.Spec
