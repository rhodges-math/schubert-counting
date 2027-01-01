module

public import SchubertCounting.Paper.CountingFormulaFiber
public import SchubertCounting.Paper.CountingFormulaBruhat

/-!
# Theorem 1.5: the positive formula for Schubert coefficients

For a balanced triple `(u, v; w)` with `u ≤ w` and `v ≤ w`, set `a = w₀u`, `a' = w₀v`, `z = w₀w`
(§2.4, `w₀ = Fin.revPerm`). For every linearly independent strictly Monge choice of values `ω`,
`c^w_{u,v} = ∑_{consistent labels} |det 𝓔|` (1.6).

The coefficient enters through the consumed interface `GeneralCount` (at every valued target
`g` the intersection (2.7) has exactly `c^w_{u,v}` points, all inside the charts), and the linear
independence of the parameter values at every solution through `ParamIndependence` (see
`CountingFormulaSetup`). Positions are zero-based (`Fin n`).
* `valuedTarget`, `isValuedTarget_valuedTarget`: the target `g_e = s^{ω_e}` (lower entries).
* `existsUnique_label`: each chart solution determines a unique consistent label, with
  parameter values `W`.
* `card_chartSolution_eq_formulaSum`: the chart solutions are `∑ |det 𝓔|` in number.
* `schubert_count_formula`: **Theorem 1.5**.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux BruhatIntervals.TypeA

variable {n : ℕ}

/-- **The valued target** `g_e = s^{ω_e}` on and below the diagonal, `0` above. -/
noncomputable def valuedTarget {b : ℕ} (ω : LowerPos n → Fin b → ℚ) :
    Matrix (Fin n) (Fin n) (IterPuiseux b) :=
  fun r c => if h : c ≤ r then IterPuiseux.monomial b (ω (LowerPos.mk r c h)) else 0

/-- The target `g_e = s^{ω_e}` is a valued target. -/
theorem isValuedTarget_valuedTarget {b : ℕ} (ω : LowerPos n → Fin b → ℚ) :
    IsValuedTarget ω (valuedTarget ω) := by
  refine ⟨fun r c h => by simp [valuedTarget, not_le.2 h], fun e => ?_⟩
  have he : valuedTarget ω e.row e.col = IterPuiseux.monomial b (ω e) := by
    simp only [valuedTarget, e.col_le_row, ↓reduceDIte]
    rfl
  rw [he]
  exact ⟨monomial_ne_zero b _, valVec_monomial b _⟩

variable {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin (numLower n) → ℚ}
  {T : Matrix (Fin n) (Fin n) (IterPuiseux (numLower n))}

/-- **Each chart solution determines a unique consistent label** with parameter values `W`:
the label of the cosets of the target values modulo the span of `W`. -/
theorem existsUnique_label
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (hT : IsValuedTarget ω T)
    (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    {q : Fin (numParams a a' z) → IterPuiseux (numLower n)} (hq : ChartSolution a a' z T q)
    (hW : LinearIndependent ℚ fun i => valVec (numLower n) (q i)) :
    ∃! L, L ∈ consistentLabels a a' z ω ∧ ∀ i, valVec (numLower n) (q i) = L.values ω i := by
  set S := ValuedSolution.ofChart hz hz' hT hq hW
  have hc := S.card_anchor_cosetLabel hω hdim
  have hSW : S.W = fun i => valVec (numLower n) (q i) := rfl
  refine ⟨ValuedSolution.solutionLabel hc, ⟨(mem_consistentLabels _ _ _ ω).2
    ⟨ValuedSolution.isLabel_solutionLabel hc hω hdim,
      ValuedSolution.isConsistent_solutionLabel hc hω hdim⟩, fun i => ?_⟩, ?_⟩
  · rw [ValuedSolution.values_solutionLabel hc hω hdim, hSW]
  · rintro L ⟨hL, hv⟩
    refine ValuedSolution.eq_solutionLabel hc hω hdim ((mem_consistentLabels _ _ _ ω).1 hL).1 ?_
    rw [hSW]
    exact funext fun i => (hv i).symm

/-- **The chart solutions are `∑_{consistent labels} |det 𝓔|` in number.** -/
theorem card_chartSolution_eq_formulaSum
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (hT : IsValuedTarget ω T)
    (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hind : ∀ q, ChartSolution a a' z T q →
      LinearIndependent ℚ fun i => valVec (numLower n) (q i)) :
    Nat.card {q // ChartSolution a a' z T q} = formulaSum a a' z ω := by
  have hex : ∀ q : {q // ChartSolution a a' z T q}, ∃ L : consistentLabels a a' z ω,
      ∀ i, valVec (numLower n) (q.1 i) = L.1.values ω i := fun q => by
    obtain ⟨L, ⟨hL, hv⟩, -⟩ := existsUnique_label hz hz' hT hω hdim q.2 (hind q.1 q.2)
    exact ⟨⟨L, hL⟩, hv⟩
  choose lab hlab₀ using hex
  have hlab : ∀ q L, lab q = L ↔ ∀ i, valVec (numLower n) (q.1 i) = L.1.values ω i := by
    intro q L
    refine ⟨fun h => h ▸ hlab₀ q, fun h => Subtype.ext ?_⟩
    obtain ⟨L₀, -, hu⟩ := existsUnique_label hz hz' hT hω hdim q.2 (hind q.1 q.2)
    exact (hu _ ⟨(lab q).2, hlab₀ q⟩).trans (hu _ ⟨L.2, h⟩).symm
  have hfib : ∀ L : consistentLabels a a' z ω, Nat.card {q // lab q = L} = L.1.weight := by
    intro L
    obtain ⟨hL, hA⟩ := (mem_consistentLabels _ _ _ ω).1 L.2
    rw [← card_labelSolutions hL hA hT hz hz' hω]
    exact Nat.card_congr
      { toFun := fun q => ⟨q.1.1, q.1.2, (hlab q.1 L).1 q.2⟩
        invFun := fun q => ⟨⟨q.1, q.2.1⟩, (hlab _ L).2 q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hfin : ∀ L : consistentLabels a a' z ω, Finite {q // lab q = L} := fun L =>
    Nat.finite_of_card_ne_zero (by
      rw [hfib L, Label.weight]
      exact Int.natAbs_ne_zero.2 ((mem_consistentLabels _ _ _ ω).1 L.2).1.det_ne)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv lab), Nat.card_sigma]
  calc ∑ L : consistentLabels a a' z ω, Nat.card {q // lab q = L}
      = ∑ L : consistentLabels a a' z ω, L.1.weight := Finset.sum_congr rfl fun L _ => hfib L
    _ = formulaSum a a' z ω := Finset.sum_coe_sort _ _

/-- **Theorem 1.5.** For a balanced triple `(u, v; w)` with `u ≤ w` and `v ≤ w`, and every
linearly independent strictly Monge choice of values `ω`, the Schubert coefficient `c = c^w_{u,v}`
is the sum of `|det 𝓔|` over the consistent labels (1.6). Here `a = w₀u`, `a' = w₀v`,
`z = w₀w`; the coefficient enters as the point count `GeneralCount`, and the independence of the
parameter values as `ParamIndependence`. -/
theorem schubert_count_formula (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) {c : ℕ}
    (hcount : GeneralCount (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) c)
    (hind : ParamIndependence (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))
    (ω : LowerPos n → Fin (numLower n) → ℚ) (hω : LinearIndependent ℚ ω)
    (hM : IsStrictMonge ω) :
    c = formulaSum (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω := by
  have hz := bruhatLE_rev_mul_iff.2 hu
  have hz' := bruhatLE_rev_mul_iff.2 hv
  have hT := isValuedTarget_valuedTarget ω
  rw [← card_chartSolution hz hz' (hcount ω hω hM _ hT)]
  exact card_chartSolution_eq_formulaSum hz hz' hT hω
    (card_allowedPos_add_numParams u v w hbal hz hz') (hind ω hω hM _ hT)

end Counting
