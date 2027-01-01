module

public import SchubertCounting.Paper.CountingSpanLexResidueUnique
public import SchubertCounting.Paper.CountingFormulaFiber

/-! # The lexicographic label fiber has at most as many points as the residue torus -/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial BruhatIntervals.TypeA

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}
variable {L : Label n (numParams a a' z)} {T : Matrix (Fin n) (Fin n) (IterPuiseux b)}

local notation "σ" => Fin (numParams a a' z)

/-- A lexicographic label fiber has at most its determinant weight by reduction to the
residue torus and uniqueness at each simple residue root. -/
theorem card_lexLabelSolutions_le (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L)
    (hT : IsValuedTarget ω T) (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') (hω : LinearIndependent ℚ ω) :
    Nat.card {q : σ → IterPuiseux b //
      ChartSolution a a' z T q ∧ ∀ i, valVec b (q i) = L.values ω i} ≤ L.weight := by
  classical
  let S := {q : σ → IterPuiseux b //
    ChartSolution a a' z T q ∧ ∀ i, valVec b (q i) = L.values ω i}
  have hNorm (q : S) : ∃ r : LiftZeros hL hT,
      (fun i => IterPuiseux.monomial b (L.values ω i) * (r.val i : IterPuiseux b)) = q.val := by
    have hr (i : σ) : ∃ h : IterPuiseux.monomial b (-L.values ω i) * q.val i ∈ integers b,
        residue b ⟨_, h⟩ ≠ 0 :=
      ne_zero_valVec_eq_zero_iff.mp ⟨mul_ne_zero (monomial_ne_zero b _) (q.property.1.1 i), by
        rw [valVec_mul b (monomial_ne_zero b _) (q.property.1.1 i), valVec_monomial,
          q.property.2 i, neg_add_cancel]⟩
    let r : σ → integers b := fun i => ⟨_, (hr i).1⟩
    have hq : (fun i => IterPuiseux.monomial b (L.values ω i) * (r i : IterPuiseux b)) = q.val :=
      funext fun i => by
        show IterPuiseux.monomial b (L.values ω i) *
          (IterPuiseux.monomial b (-L.values ω i) * q.val i) = q.val i
        rw [← mul_assoc, ← monomial_add, add_neg_cancel, monomial_zero, one_mul]
    have hRes (i : σ) : residue b (r i) ≠ 0 := (hr i).2
    have hSys := (chartSolution_scaled_iff hL hA hT ha ha' hω hRes).mp (hq ▸ q.property.1)
    exact ⟨⟨r, hRes, hSys⟩, hq⟩
  choose F hF using hNorm
  let R : S → TorusZeros hL hT := fun q =>
    ⟨fun i => residue b ((F q).val i), (F q).property.1, fun k => by
      rw [← eval_map_liftSystem hL hA hT hω, ← residue_eval, (F q).property.2 k, map_zero]⟩
  have hInj : Function.Injective R := by
    intro q q' he
    have hρ (i : σ) : residue b ((F q).val i) = residue b ((F q').val i) :=
      congrFun (congrArg Subtype.val he) i
    have hJ := (lift_hyps hL hA hT hω (R q')).2.ne_zero
    have hNorm := lexRoots_eq_of_residue_eq b (liftSystem hL hT)
      (F q).property.2 (F q').property.2 hρ hJ
    exact Subtype.ext ((hF q).symm.trans (hNorm ▸ hF q'))
  let _ : Finite (TorusZeros hL hT) := Nat.finite_of_card_ne_zero (by
    rw [card_torusZeros_eq hL hA hT hω, Label.weight]
    exact Int.natAbs_ne_zero.mpr hL.det_ne)
  exact (Nat.card_le_card_of_injective R hInj).trans_eq (card_torusZeros_eq hL hA hT hω)

end Counting
