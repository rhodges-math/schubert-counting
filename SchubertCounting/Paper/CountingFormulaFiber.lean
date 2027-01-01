module

public import SchubertCounting.Paper.CountingFormulaLift

/-!
# The `|det 𝓔|` chart solutions of a consistent label (proof of Theorem 1.5)

The reduced equations `g⁰_e = c_e g⁰_{j(e)} r^{α_e}` have `|det 𝓔|` solutions on the torus, and
each lifts uniquely to the valuation ring (Hensel lifting), since the Jacobian is invertible.
* `chartSolution_scaled_iff`: for `q = s^W r` with `r` units of the valuation ring, `q` is a chart
  solution iff `r` solves the normalized system;
* `card_labelSolutions`: the chart solutions with values `W` are `|det 𝓔|` in number.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}
  {L : Label n (numParams a a' z)} (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L)
  {T : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hT : IsValuedTarget ω T)
  (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
  (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
  (hω : LinearIndependent ℚ ω)

/-- `s^W r` has values `W` when the `r_i` are units of the valuation ring. -/
theorem valVec_scaled (W : Fin (numParams a a' z) → Fin b → ℚ)
    {r : Fin (numParams a a' z) → integers b} (hr : ∀ i, residue b (r i) ≠ 0)
    (i : Fin (numParams a a' z)) :
    IterPuiseux.monomial b (W i) * (r i : IterPuiseux b) ≠ 0 ∧
      valVec b (IterPuiseux.monomial b (W i) * (r i : IterPuiseux b)) = W i := by
  have h := ne_zero_valVec_eq_zero_iff.2 ⟨(r i).2, hr i⟩
  refine ⟨mul_ne_zero (monomial_ne_zero b _) h.1, ?_⟩
  rw [valVec_mul b (monomial_ne_zero b _) h.1, valVec_monomial, h.2, add_zero]

include hL hA hz hz' hω in
/-- **The chart solutions at `q = s^W r`** are the solutions `r` of the normalized system. -/
theorem chartSolution_scaled_iff {r : Fin (numParams a a' z) → integers b}
    (hr : ∀ i, residue b (r i) ≠ 0) :
    ChartSolution a a' z T (fun i => IterPuiseux.monomial b (L.values ω i) * (r i : IterPuiseux b))
      ↔ ∀ k, MvPolynomial.eval r (liftSystem hL hT k) = 0 := by
  set q := fun i => IterPuiseux.monomial b (L.values ω i) * (r i : IterPuiseux b)
  have hq : ∀ i, q i ≠ 0 := fun i => (valVec_scaled _ hr i).1
  have hv : (fun i => valVec b (q i)) = L.values ω := funext fun i => (valVec_scaled _ hr i).2
  have hind : LinearIndependent ℚ fun i => valVec b (q i) := by
    rw [hv]; exact Label.linearIndependent_values hL hω
  rw [chartSolution_iff_equations hz hz' hT.1 (fun k => (hT.2 (LowerPos.mk k k le_rfl)).1) L hq
    (aeval_ne_zero hq hind hA.1)]
  have hκ := labelShift_nonneg hL hA
  constructor
  · intro h k
    exact (labelEquation_scaled hT.2 L (L.values ω) (hκ _) r).1 (h _)
  · intro h e
    by_cases he : L.anchor e = e
    · rw [← (anchorRows_labelCol hL e).trans he]
      exact labelEquation_anchor L T q _
    · obtain ⟨k, rfl⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
      exact (labelEquation_scaled hT.2 L (L.values ω) (hκ _) r).2 (h k)

/-- The solutions of the normalized system with unit coordinates. -/
def LiftZeros : Type :=
  {r : Fin (numParams a a' z) → integers b // (∀ i, residue b (r i) ≠ 0) ∧
    ∀ k, MvPolynomial.eval r (liftSystem hL hT k) = 0}

/-- The solutions on the torus of the reduced system. -/
def TorusZeros : Type :=
  {ρ : Fin (numParams a a' z) → ℂ // (∀ j, ρ j ≠ 0) ∧
    ∀ k, MvPolynomial.eval ρ (torusPoly (liftA hL hT k) (liftB hL hT k) (liftβ ω L k)
      (liftγ ω hL k)) = 0}

include hA hω in
/-- The reduced system at `ρ` is the reduction of the normalized system. -/
theorem eval_map_liftSystem (ρ : Fin (numParams a a' z) → ℂ) (k : Fin (numParams a a' z)) :
    MvPolynomial.eval ρ ((liftSystem hL hT k).map (residue b)) =
      MvPolynomial.eval ρ (torusPoly (liftA hL hT k) (liftB hL hT k) (liftβ ω L k)
        (liftγ ω hL k)) := by
  rw [map_liftSystem hL hA hT hω]

include hA hω in
/-- The hypotheses of Hensel lifting (invertible Jacobian) hold at every solution on the torus. -/
theorem lift_hyps (ρ : TorusZeros hL hT) :
    (∀ k, MvPolynomial.eval ρ.1 ((liftSystem hL hT k).map (residue b)) = 0) ∧
      IsUnit (jacobianAt (fun k => (liftSystem hL hT k).map (residue b)) ρ.1).det := by
  refine ⟨fun k => (eval_map_liftSystem hL hA hT hω ρ.1 k).trans (ρ.2.2 k), ?_⟩
  have hF : (fun k => (liftSystem hL hT k).map (residue b)) = fun k =>
      torusPoly (liftA hL hT k) (liftB hL hT k) (liftβ ω L k) (liftγ ω hL k) :=
    funext fun k => map_liftSystem hL hA hT hω k
  rw [hF]
  refine isUnit_det_jacobianAt _ _ _ _ (liftA_ne hL hA hT) ?_ ρ.2.1 ρ.2.2
  rw [torusExp_eq_exponentMatrix hL hA hω]
  exact hL.det_ne

include hA hω in
/-- **Hensel lifting applied**: reduction is a bijection from the solutions of the normalized
system onto the solutions on the torus of the reduced system. -/
theorem card_liftZeros : Nat.card (LiftZeros hL hT) = Nat.card (TorusZeros hL hT) := by
  refine Nat.card_eq_of_bijective (fun r => ⟨fun i => residue b (r.1 i), r.2.1, fun k => ?_⟩)
    ⟨fun r r' h => ?_, fun ρ => ?_⟩
  · rw [← eval_map_liftSystem hL hA hT hω, ← residue_eval, r.2.2 k, map_zero]
  · have h' := congrArg Subtype.val h
    simp only at h'
    set ρ : TorusZeros hL hT := ⟨fun i => residue b (r.1 i), r.2.1, fun k => by
      rw [← eval_map_liftSystem hL hA hT hω, ← residue_eval, r.2.2 k, map_zero]⟩
    have hy := lift_hyps hL hA hT hω ρ
    obtain ⟨x, -, hx⟩ := (puiseux b).2 _ ρ.1 hy.1 hy.2
    refine Subtype.ext ((hx r.1 ⟨fun i => rfl, r.2.2⟩).trans (hx r'.1 ⟨fun i => ?_, r'.2.2⟩).symm)
    exact (congrFun h' i).symm
  · have hy := lift_hyps hL hA hT hω ρ
    obtain ⟨x, ⟨hx0, hx⟩, -⟩ := (puiseux b).2 _ ρ.1 hy.1 hy.2
    exact ⟨⟨x, fun i => by rw [hx0]; exact ρ.2.1 i, hx⟩, Subtype.ext (funext hx0)⟩

include hA hω in
/-- There are `|det 𝓔|` solutions on the torus of the reduced system. -/
theorem card_torusZeros_eq : Nat.card (TorusZeros hL hT) = L.weight := by
  have h := card_torusZeros (liftA hL hT) (liftB hL hT) (liftβ ω L) (liftγ ω hL)
    (liftA_ne hL hA hT) (liftB_ne hL hA hT)
    (by rw [torusExp_eq_exponentMatrix hL hA hω]; exact hL.det_ne)
  rw [torusExp_eq_exponentMatrix hL hA hω] at h
  exact h

include hL hA hT hz hz' hω in
/-- **The chart solutions with values `W` are `|det 𝓔|` in number** (the converse). -/
theorem card_labelSolutions :
    Nat.card {q : Fin (numParams a a' z) → IterPuiseux b //
      ChartSolution a a' z T q ∧ ∀ i, valVec b (q i) = L.values ω i} = L.weight := by
  rw [← card_torusZeros_eq hL hA hT hω, ← card_liftZeros hL hA hT hω]
  symm
  refine Nat.card_eq_of_bijective (fun r => ⟨fun i => IterPuiseux.monomial b (L.values ω i) *
      (r.1 i : IterPuiseux b), (chartSolution_scaled_iff hL hA hT hz hz' hω r.2.1).2 r.2.2,
      fun i => (valVec_scaled _ r.2.1 i).2⟩) ⟨fun r r' h => ?_, fun q => ?_⟩
  · have h' := congrArg Subtype.val h
    simp only at h'
    exact Subtype.ext (funext fun i => Subtype.ext
      (mul_left_cancel₀ (monomial_ne_zero b _) (congrFun h' i)))
  · have hn : ∀ i, q.1 i ≠ 0 := q.2.1.1
    have hr : ∀ i, ∃ h : IterPuiseux.monomial b (-L.values ω i) * q.1 i ∈ integers b,
        residue b ⟨_, h⟩ ≠ 0 := fun i =>
      ne_zero_valVec_eq_zero_iff.1 ⟨mul_ne_zero (monomial_ne_zero b _) (hn i), by
        rw [valVec_mul b (monomial_ne_zero b _) (hn i), valVec_monomial, q.2.2 i,
          neg_add_cancel]⟩
    set r : Fin (numParams a a' z) → integers b := fun i => ⟨_, (hr i).fst⟩
    have hq : (fun i => IterPuiseux.monomial b (L.values ω i) * (r i : IterPuiseux b)) = q.1 :=
      funext fun i => by
        show IterPuiseux.monomial b (L.values ω i) *
          (IterPuiseux.monomial b (-L.values ω i) * q.1 i) = q.1 i
        rw [← mul_assoc, ← monomial_add, add_neg_cancel, monomial_zero, one_mul]
    have hres : ∀ i, residue b (r i) ≠ 0 := fun i => (hr i).snd
    have hsol := (chartSolution_scaled_iff hL hA hT hz hz' hω hres).1 (hq ▸ q.2.1)
    exact ⟨⟨r, hres, hsol⟩, Subtype.ext hq⟩

end Counting
