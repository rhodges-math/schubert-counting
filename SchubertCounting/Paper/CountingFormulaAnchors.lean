module

public import SchubertCounting.Paper.CountingFormulaCoset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The cosets of the target values (proof of Theorem 1.5)

At a solution, the target values `ω_e` modulo the span of the parameter values `W` fall into
cosets; the first position of each coset is its canonical anchor (`canon`).
* `card_canon_ge`: the `N` independent target values span a space of dimension `N` (in any
  number `b` of variables), so modulo the span of `W` there are at least `m = N - ℓ(w)` cosets.
* `exists_lowest_canon`: for `m` canonical anchors, the lowest summand of Cramer's rule shows that
  every position lies in the coset of one of them;
* `card_canon`: hence there are exactly `m` cosets.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial Matrix

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}

namespace ValuedSolution

variable (S : ValuedSolution a a' z ω)

/-- Lying in the same coset is reflexive. -/
theorem sameCoset_refl (e : LowerPos n) : S.SameCoset e e := by
  rw [SameCoset, sub_self]; exact Submodule.zero_mem _

/-- Lying in the same coset is symmetric. -/
theorem sameCoset_symm {e e' : LowerPos n} (h : S.SameCoset e e') : S.SameCoset e' e := by
  rw [SameCoset, ← neg_sub]; exact Submodule.neg_mem _ h

/-- Lying in the same coset is transitive. -/
theorem sameCoset_trans {e e' e'' : LowerPos n} (h : S.SameCoset e e')
    (h' : S.SameCoset e' e'') : S.SameCoset e e'' := by
  rw [SameCoset, ← sub_add_sub_cancel _ (ω e')]; exact Submodule.add_mem _ h h'

open Classical in
/-- The positions in the coset of `e`. -/
noncomputable def coset (e : LowerPos n) : Finset (LowerPos n) :=
  Finset.univ.filter fun e' => S.SameCoset e' e

/-- Membership in a coset. -/
theorem mem_coset {e e' : LowerPos n} : e' ∈ S.coset e ↔ S.SameCoset e' e := by
  simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `e` lies in its own coset. -/
theorem mem_coset_self (e : LowerPos n) : e ∈ S.coset e :=
  S.mem_coset.2 (S.sameCoset_refl e)

/-- **The canonical anchor**: the first position of the coset of `e`. -/
noncomputable def canon (e : LowerPos n) : LowerPos n :=
  (S.coset e).min' ⟨e, S.mem_coset_self e⟩

/-- The canonical anchor lies in the coset. -/
theorem sameCoset_canon (e : LowerPos n) : S.SameCoset (S.canon e) e :=
  S.mem_coset.1 (Finset.min'_mem (S.coset e) ⟨e, S.mem_coset_self e⟩)

/-- The canonical anchor is the first position of the coset. -/
theorem canon_le {e e' : LowerPos n} (h : S.SameCoset e' e) : S.canon e ≤ e' :=
  Finset.min'_le _ _ (S.mem_coset.2 h)

/-- Positions in the same coset have the same canonical anchor. -/
theorem canon_eq {e e' : LowerPos n} (h : S.SameCoset e e') : S.canon e = S.canon e' :=
  le_antisymm (S.canon_le (S.sameCoset_trans (S.sameCoset_canon e') (S.sameCoset_symm h)))
    (S.canon_le (S.sameCoset_trans (S.sameCoset_canon e) h))

/-- The canonical anchor of a canonical anchor is itself. -/
theorem canon_canon (e : LowerPos n) : S.canon (S.canon e) = S.canon e :=
  S.canon_eq (S.sameCoset_canon e)

/-- Canonical anchors in the same coset are equal. -/
theorem eq_of_canon {c c' : LowerPos n} (hc : S.canon c = c) (hc' : S.canon c' = c')
    (h : S.SameCoset c c') : c = c' := by
  rw [← hc, ← hc', S.canon_eq h]

open Classical in
/-- The canonical anchors. -/
noncomputable def canonSet : Finset (LowerPos n) := Finset.univ.filter fun e => S.canon e = e

/-- Membership in the canonical anchors. -/
theorem mem_canonSet {e : LowerPos n} : e ∈ S.canonSet ↔ S.canon e = e := by
  simp only [canonSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **At least `m` cosets**: the `N` independent target values span a space of
dimension `N`, and modulo the span of the `ℓ(w)` values `W` it has dimension at least
`N - ℓ(w)`. -/
theorem card_canon_ge (hω : LinearIndependent ℚ ω) :
    numLower n ≤ S.canonSet.card + numParams a a' z := by
  classical
  have hle : Submodule.span ℚ (Set.range ω) ≤
      Submodule.span ℚ ((S.canonSet.image ω : Finset _) : Set (Fin b → ℚ)) ⊔
        Submodule.span ℚ (Set.range S.W) := by
    rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    have h1 : ω (S.canon e) ∈ Submodule.span ℚ
        ((S.canonSet.image ω : Finset _) : Set (Fin b → ℚ)) :=
      Submodule.subset_span (by
        simp only [Finset.coe_image]
        exact ⟨S.canon e, S.mem_canonSet.2 (S.canon_canon e), rfl⟩)
    have h2 := S.sameCoset_symm (S.sameCoset_canon e)
    rw [SameCoset] at h2
    rw [show ω e = ω (S.canon e) + (ω e - ω (S.canon e)) by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have h3 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hω] at h3
  have h0 : Fintype.card (LowerPos n) = numLower n := rfl
  have h4 := Submodule.finrank_add_le_finrank_add_finrank
    (Submodule.span ℚ ((S.canonSet.image ω : Finset _) : Set (Fin b → ℚ)))
    (Submodule.span ℚ (Set.range S.W))
  have h5 := finrank_span_finset_le_card (R := ℚ) (S.canonSet.image ω)
  have h6 := finrank_range_le_card (R := ℚ) S.W
  have h7 := Finset.card_image_le (s := S.canonSet) (f := ω)
  simp only [Set.finrank, Fintype.card_fin] at h5 h6
  omega

/-- **Every position lies in the coset of one of `m` positions in distinct cosets**: that of
the lowest summand of Cramer's rule. -/
theorem exists_sameCoset_rows (rows : AllowedPos z → LowerPos n)
    (hrows : ∀ f g, S.SameCoset (rows f) (rows g) → f = g) (e : LowerPos n) :
    ∃ f, S.SameCoset e (rows f) := by
  obtain ⟨f₀, -, hv, -⟩ := S.exists_lowest_column rows hrows e
  refine ⟨f₀, ?_⟩
  have : ω e - ω (rows f₀) = polyVec S.W ((formalMatrix a a' z *
      adjugate (rowsMat a a' z rows)) e f₀) - polyVec S.W (rowsMat a a' z rows).det := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, hv, add_comm]
  rw [SameCoset, this]
  exact Submodule.sub_mem _ (polyVec_mem_span _ _) (polyVec_mem_span _ _)

/-- **Exactly `m` cosets**, when `m + ℓ(w) = N`. -/
theorem card_canon (hω : LinearIndependent ℚ ω)
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n) :
    S.canonSet.card = Fintype.card (AllowedPos z) := by
  have hge := S.card_canon_ge hω
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (α := AllowedPos z) (β := S.canonSet) (by rw [Fintype.card_coe]; omega)
  have hrows : ∀ f g, S.SameCoset (emb f).1 (emb g).1 → f = g := fun f g h =>
    emb.injective (Subtype.ext (S.eq_of_canon (S.mem_canonSet.1 (emb f).2)
      (S.mem_canonSet.1 (emb g).2) h))
  have hsub : S.canonSet ⊆ Finset.univ.image fun f => (emb f).1 := by
    intro c hc
    obtain ⟨f, hf⟩ := S.exists_sameCoset_rows (fun f => (emb f).1) hrows c
    exact Finset.mem_image.2 ⟨f, Finset.mem_univ _,
      (S.eq_of_canon (S.mem_canonSet.1 hc) (S.mem_canonSet.1 (emb f).2) hf).symm⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ] at this
  omega

end ValuedSolution

end Counting
