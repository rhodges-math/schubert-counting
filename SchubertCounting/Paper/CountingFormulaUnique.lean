module

public import SchubertCounting.Paper.CountingFormulaLabel

/-!
# The label of a solution is unique (proof of Theorem 1.5)

"Conversely the anchor differences of any compatible label must lie in the span of `W`. Since
there are exactly `m` cosets among the target values and exactly `m` classes in a label, no other
partition is possible." With the values `W` fixed, (2.37) then determines the rows.
* `eq_solutionLabel`: a label whose values are `W` is the label of the solution.
* `ValuedSolution.ofChart`: a chart solution at a valued target, with independent parameter
  values, as a solution in coordinates (`chartSolution_iff`).
* `existsUnique_labelAt`: each such chart solution determines a unique consistent label with
  parameter values `W`, over `IterPuiseux b` for any number `b` of variables.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial Matrix

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

namespace ValuedSolution

variable {S : ValuedSolution a a' z ω}

/-- The classes of a label with values `W` lie in cosets. -/
theorem sameCoset_anchor {L : Label n (numParams a a' z)} (hL : L.IsLabel z)
    (hv : L.values ω = S.W) (e : LowerPos n) : S.SameCoset e (L.anchor e) := by
  by_cases he : L.anchor e = e
  · rw [he]; exact S.sameCoset_refl e
  · rw [SameCoset, ← Label.rowVal_values hL ω he, hv]
    exact rowVal_mem_span _ _

/-- **Uniqueness of the label**: a label whose values (2.37) are the values `W` of
the parameters of the solution is the label of the solution. -/
theorem eq_solutionLabel (hc : Fintype.card S.cosetLabel.Anchor = Fintype.card (AllowedPos z))
    (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    {L : Label n (numParams a a' z)} (hL : L.IsLabel z) (hv : L.values ω = S.W) :
    L = solutionLabel hc := by
  have hco := sameCoset_anchor hL hv
  let φ : L.Anchor → S.canonSet := fun x => ⟨S.canon x.1, S.mem_canonSet.2 (S.canon_canon _)⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc'⟩
    refine ⟨⟨L.anchor c, hL.anchor_anchor c⟩, Subtype.ext ?_⟩
    show S.canon (L.anchor c) = c
    rw [← S.canon_eq (hco c), S.mem_canonSet.1 hc']
  have hinj : Function.Injective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, by
      rw [hL.card_anchor, Fintype.card_coe, S.card_canon hω hdim]⟩ |>.1
  have hanc : ∀ e, L.anchor e = S.canon e := by
    intro e
    have h1 : L.anchor e = L.anchor (S.canon e) := by
      have := @hinj ⟨L.anchor e, hL.anchor_anchor e⟩ ⟨L.anchor (S.canon e),
        hL.anchor_anchor _⟩ (Subtype.ext (by
          show S.canon (L.anchor e) = S.canon (L.anchor (S.canon e))
          rw [← S.canon_eq (hco e), ← S.canon_eq (hco (S.canon e)), S.canon_canon]))
      exact congrArg Subtype.val this
    rw [h1]
    refine le_antisymm (hL.anchor_le _) ?_
    have h2 := S.canon_le (S.sameCoset_symm (hco (S.canon e)))
    rwa [S.canon_canon] at h2
  have hrow : ∀ e, L.row e = labelRow hc e := by
    intro e
    by_cases he : S.canon e = e
    · rw [hL.row_anchor e (by rw [hanc, he]), labelRow_anchor hc he]
    · refine rowVal_injective (W := S.W) S.indep ?_
      rw [rowVal_labelRow hc, ← hanc, ← hv, Label.rowVal_values hL ω (by rwa [hanc])]
  cases L with
  | mk anchor row =>
    simp only [solutionLabel, Label.mk.injEq]
    exact ⟨funext hanc, funext hrow⟩

end ValuedSolution

/-- **A chart solution in coordinates**: at a valued target, a chart solution with independent
parameter values gives a solution `g_e = (M(q) s)_e` (`chartSolution_iff`). -/
noncomputable def ValuedSolution.ofChart
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hT : IsValuedTarget ω T)
    {q : Fin (numParams a a' z) → IterPuiseux b} (hq : ChartSolution a a' z T q)
    (hW : LinearIndependent ℚ fun i => valVec b (q i)) :
    ValuedSolution a a' z ω where
  T := T
  q := q
  s := Classical.choose ((chartSolution_iff hz hz' hT.1
    fun k => (hT.2 (LowerPos.mk k k le_rfl)).1).1 hq).2
  T_ne e := (hT.2 e).1
  valVec_T e := (hT.2 e).2
  q_ne := hq.1
  indep := hW
  eq_mulVec := Classical.choose_spec ((chartSolution_iff hz hz' hT.1
    fun k => (hT.2 (LowerPos.mk k k le_rfl)).1).1 hq).2


/-- **Each chart solution determines a unique consistent label** with parameter values `W`,
in any number `b` of variables: the label of the cosets of the target values modulo
the span of `W`. -/
theorem existsUnique_labelAt
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) (IterPuiseux b)} (hT : IsValuedTarget ω T)
    (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    {q : Fin (numParams a a' z) → IterPuiseux b} (hq : ChartSolution a a' z T q)
    (hW : LinearIndependent ℚ fun i => valVec b (q i)) :
    ∃! L, L ∈ consistentLabels a a' z ω ∧ ∀ i, valVec b (q i) = L.values ω i := by
  set S := ValuedSolution.ofChart hz hz' hT hq hW
  have hc := S.card_anchor_cosetLabel hω hdim
  have hSW : S.W = fun i => valVec b (q i) := rfl
  refine ⟨ValuedSolution.solutionLabel hc, ⟨(mem_consistentLabels _ _ _ ω).2
    ⟨ValuedSolution.isLabel_solutionLabel hc hω hdim,
      ValuedSolution.isConsistent_solutionLabel hc hω hdim⟩, fun i => ?_⟩, ?_⟩
  · rw [ValuedSolution.values_solutionLabel hc hω hdim, hSW]
  · rintro L ⟨hL, hv⟩
    refine ValuedSolution.eq_solutionLabel hc hω hdim ((mem_consistentLabels _ _ _ ω).1 hL).1 ?_
    rw [hSW]
    exact funext fun i => (hv i).symm

end Counting
