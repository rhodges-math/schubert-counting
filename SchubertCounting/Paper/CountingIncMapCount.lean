module

public import SchubertCounting.Paper.CountingIncMapScalar
public import SchubertCounting.Paper.CountingIncidenceFiberOpen

/-! # The incidence count (Proposition 2.28)

Let `w = (u, v; w)` be balanced with `u ≤ w` and `v ≤ w`, and put `a = w₀u`, `a' = w₀v`,
`z = w₀w`. The scheme of solutions `𝒳_g` is `chartIncidenceFiber a a' z g`, the spectrum of
`ChartIncidenceAlgebra a a' z g`; its `K`-points are the tuples `q ∈ (K^×)^{ℓ(w)}` with
`g ∈ im Inc(q)` (`chartIncidenceAlgebraFieldImagePoints`). The morphism
`chartIncidenceToRichardson` sends a point of `𝒳_g` to the pair of flags given by the Deodhar
parametrizations of the two open Deodhar components; it lands in the scheme of pairs
satisfying (2.7).

* `incidence_count`: **Proposition 2.28**, on the nonempty principal open `p ≠ 0` of `B⁻`
  defined over `𝕜`, with `Inc(q)` the scalar incidence matrix of Definition 2.15 for
  `L_F = X(x)` and `L_G = Y(y)`.
-/

@[expose] public section

namespace Counting.IncMap

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial BruhatIntervals.TypeA
open Incidence SchubertIntersections

variable {n : ℕ} {k : Type} [Field k] [IsAlgClosed k]

/-- **Proposition 2.28.** Let `(u, v; w)` be balanced with `u ≤ w` and `v ≤ w`. There is a nonzero
polynomial `p` over `𝕜` in the lower triangular entries (so `p ≠ 0` is a nonempty Zariski open
`𝒰_w ⊆ B⁻` defined over `𝕜`) such that for every algebraically closed `K ⊇ 𝕜` and every
`g ∈ 𝒰_w(K)`: the Deodhar parametrizations give an isomorphism from `𝒳_g` onto the scheme of
pairs of flags satisfying (2.7), which therefore lies in the product of the two open Deodhar
components; `𝒳_g` is reduced; and
`c^w_{u,v} = |𝒳_g(K)| = #{q ∈ (K^×)^{ℓ(w)} | g ∈ im Inc(q)}`. -/
theorem incidence_count (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    let a := Fin.revPerm * u
    let a' := Fin.revPerm * v
    let z := Fin.revPerm * w
    let hz := bruhatLE_rev_mul_iff.mpr hu
    let hz' := bruhatLE_rev_mul_iff.mpr hv
    ∃ p : LowerTargetRing n k, p ≠ 0 ∧
      (∃ T : Matrix (Fin n) (Fin n) k, IsLowerTri T ∧ IsUnit T ∧
        aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (T : Matrix (Fin n) (Fin n) K)
        (hT : IsLowerTri T), aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0 →
        ∃ hU : IsUnit T,
          IsIso (chartIncidenceToRichardson u v w T hT hU hz hz') ∧
          AlgebraicGeometry.IsReduced (chartIncidenceFiber a a' z T) ∧
          Nat.card (ChartIncidenceAlgebra a a' z T →ₐ[K] K) = schubertCoefficient u v w ∧
          Nat.card {q : Fin (numParams a a' z) → K // (∀ i, q i ≠ 0) ∧
            (fun e : LowerPos n => T e.row e.col) ∈ LinearMap.range
              (scalarInc z (shearX a z (xPart (paramCount a z) q))
                (shearX a' z (yPart (paramCount a z) q))).mulVecLin} =
            schubertCoefficient u v w := by
  intro a a' z hz hz'
  obtain ⟨p, hp, hT₀, hAll⟩ := exists_open_incidenceFiber_isIso (k := k) u v w hbal hu hv
  refine ⟨p, hp, hT₀, fun K _ _ _ T hT he => ?_⟩
  obtain ⟨hU, hIso, -, hRed, hCard⟩ := hAll K T hT he
  have hSet : {q : Fin (numParams a a' z) → K // (∀ i, q i ≠ 0) ∧
      (fun e : LowerPos n => T e.row e.col) ∈ LinearMap.range
        (scalarInc z (shearX a z (xPart (paramCount a z) q))
          (shearX a' z (yPart (paramCount a z) q))).mulVecLin} ≃
      {q : Fin (numParams a a' z) → K // (∀ i, q i ≠ 0) ∧ ∃ s : AllowedPos z → K,
        (fun e : LowerPos n => T e.row e.col) = paramMatrix a a' z q *ᵥ s} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun q => by
      rw [Equiv.refl_apply, incMatrix_scalar_eq_paramMatrix]
      exact and_congr Iff.rfl ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩
  refine ⟨hU, hIso, hRed, ?_, (Nat.card_congr hSet).trans hCard⟩
  exact (Nat.card_congr (chartIncidenceAlgebraFieldImagePoints a a' z hz hz' T hT)).trans hCard

end Counting.IncMap
