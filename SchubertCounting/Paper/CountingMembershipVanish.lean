module

public import SchubertCounting.Paper.CountingFormulaMain
public import SchubertCounting.Paper.CountingGenericThirdChart
public import SchubertCounting.SeriesFields.Transfer

/-!
# Vanishing off the Bruhat comparisons (§2.2)

§2.2, after (2.7): the points counted by `c^w_{u,v}` are the solutions of (2.7), pairs of flags
in `𝓡_{w₀w,w₀u}` and `𝓡_{w₀w,w₀v}`. A nonempty open Richardson variety `𝓡_{σ,ρ}` has `σ ≤ ρ`,
and left multiplication by `w₀` reverses Bruhat order, so `c^w_{u,v} = 0` unless `u ≤ w` and
`v ≤ w`.
* `exists_generic_target`: a lower target over `ℂ` whose lower entries are algebraically
  independent over a given countable field (the transfer of the monomial target `s^ω`).
* `schubertCoefficient_eq_zero_of_not_le`: the vanishing, for a balanced triple.
-/

@[expose] public section

namespace Counting

open Matrix SeriesFields BruhatIntervals BruhatIntervals.TypeA SchubertIntersections

variable {n : ℕ}

/-- A lower triangular target over `ℂ` whose lower entries are algebraically independent over a
countable subfield: the image of the monomial target `s^{ω_e}` under an isomorphism `𝔽 ≅ ℂ`
fixing the subfield. -/
theorem exists_generic_target (k₀ : Subfield ℂ) (hk₀ : Countable k₀) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, (∀ r c : Fin n, r < c → T r c = 0) ∧
      AlgebraicIndependent k₀ (fun e : LowerPos n => T e.row e.col) := by
  let Tm : LowerPos n → IterPuiseux (numLower n) := fun e =>
    IterPuiseux.monomial (numLower n) (stdWeight e)
  have hne : ∀ e, Tm e ≠ 0 := fun e => IterPuiseux.monomial_ne_zero _ _
  have hlin : LinearIndependent ℚ fun e => IterPuiseux.valVec (numLower n) (Tm e) := by
    convert (linearIndependent_stdWeight (n := n)) using 1
    funext e
    exact IterPuiseux.valVec_monomial _ _
  obtain ⟨φ, -, hP⟩ := IterPuiseux.transfer (numLower n) k₀ hk₀ Tm hne hlin
  let T : Matrix (Fin n) (Fin n) ℂ := fun r c =>
    if h : c ≤ r then φ (Tm (LowerPos.mk r c h)) else 0
  have hT : (fun e : LowerPos n => T e.row e.col) = φ ∘ Tm := by
    funext e
    simp only [T, Function.comp_apply, dite_eq_left e.col_le_row]
    rfl
  refine ⟨T, fun r c h => dite_eq_right (not_le.2 h), ?_⟩
  rw [hT, AlgebraicIndependent, injective_iff_map_eq_zero]
  intro P hP0
  by_contra hne0
  exact hP P hne0 hP0

/-- **Vanishing off the Bruhat comparisons** (§2.2): for a balanced triple,
`c^w_{u,v} = 0` unless `u ≤ w` and `v ≤ w`. -/
theorem schubertCoefficient_eq_zero_of_not_le (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (h : ¬ ((permutationCoxeterSystem n).BruhatLE u w ∧
      (permutationCoxeterSystem n).BruhatLE v w)) :
    schubertCoefficient u v w = 0 := by
  obtain ⟨k₀, hk₀, hcount⟩ := complexGeneralCount u v w hbal
  obtain ⟨T, hlow, hind⟩ := exists_generic_target (n := n) k₀ hk₀
  obtain ⟨sol, hsol, -, -⟩ := hcount T hlow hind
  by_contra hc
  obtain ⟨hF, hG, -⟩ := hsol ⟨0, Nat.pos_of_ne_zero hc⟩
  exact h ⟨bruhatLE_rev_mul_iff.1 (bruhatLE_of_inRichardson hF),
    bruhatLE_rev_mul_iff.1 (bruhatLE_of_inRichardson hG)⟩

end Counting
