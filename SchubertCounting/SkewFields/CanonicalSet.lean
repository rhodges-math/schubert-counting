module

public import SchubertCounting.SkewFields.CanonicalGreedy
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Set.Card
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-! # The canonical words of a word function

Let `f` be a function on the words `List A` with values in a field `K`, and `r` a strict total
order on words preserved by common right extension (for instance the order `≺` on words
in the free group).
The *derivative* of `f` at a prefix `p` is `s ↦ f (p ++ s)`. The canonical words
`SkewFields.canonSet f r` are the words whose derivative lies outside the span of the derivatives
at all earlier words: the first independent derivatives in the order `r`.

* They are prefix closed (`SkewFields.mem_canonSet_of_append`): a dependence on earlier
  derivatives persists after appending a common word.
* Their derivatives are linearly independent (`SkewFields.linearIndependent_canonSet`).
* If `r` is well founded on the prefixes with nonzero derivative, every derivative lies
  in the span of the derivatives at canonical words no later than it
  (`SkewFields.deriv_mem_span_canonSet`).
* For finite Hankel rank they are finite (`SkewFields.canonSet_finite`), their number is the
  Hankel rank under well-foundedness, and every canonical word
  is shorter than their number (`SkewFields.length_lt_ncard_canonSet`).
-/

@[expose] public section

namespace SkewFields

open Submodule

/-- A nonempty finite set under a transitive trichotomous relation has a largest element. -/
theorem exists_top_of_trichotomous {β : Type*} {R : β → β → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (htri : ∀ a b, R a b ∨ a = b ∨ R b a)
    [DecidableEq β] (t : Finset β) (ht : t.Nonempty) : ∃ j ∈ t, ∀ k ∈ t, k ≠ j → R k j := by
  induction t using Finset.induction_on with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, by simp⟩
    obtain ⟨j, hj, hjt⟩ := ih hne
    rcases htri a j with h | rfl | h
    · refine ⟨j, Finset.mem_insert_of_mem hj, fun k hk hkj => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact h
      · exact hjt k hk hkj
    · refine ⟨a, Finset.mem_insert_self _ _, fun k hk hka => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact absurd rfl hka
      · exact hjt k hk hka
    · refine ⟨a, Finset.mem_insert_self _ _, fun k hk hka => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact absurd rfl hka
      · by_cases hkj : k = j
        · rw [hkj]; exact h
        · exact htrans _ _ _ (hjt k hk hkj) h

section CanonSet

variable {A K : Type*} [Field K] (f : List A → K) (r : List A → List A → Prop)

/-- The canonical words: the words whose derivative `s ↦ f (p ++ s)` lies outside the
span of the derivatives at all earlier words in the order `r`. -/
def canonSet : Set (List A) :=
  {p | (fun s => f (p ++ s)) ∉ span K ((fun q s => f (q ++ s)) '' {q | r q p})}

variable {f r}

/-- A word is canonical exactly when its derivative is outside the span of the derivatives at
earlier words. -/
theorem mem_canonSet {p : List A} :
    p ∈ canonSet f r ↔ (fun s => f (p ++ s)) ∉ span K ((fun q s => f (q ++ s)) '' {q | r q p}) :=
  Iff.rfl

/-- Prefix closure: a dependence on earlier derivatives persists after appending a word. -/
theorem mem_canonSet_of_append (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) {p w : List A}
    (h : p ++ w ∈ canonSet f r) : p ∈ canonSet f r := by
  rw [mem_canonSet] at h ⊢
  intro hp
  apply h
  have hm := Submodule.mem_map_of_mem (f := LinearMap.funLeft K K (fun s => w ++ s)) hp
  rw [Submodule.map_span, ← Set.image_comp] at hm
  have e1 : (LinearMap.funLeft K K (fun s => w ++ s)) (fun s => f (p ++ s)) =
      fun s => f (p ++ w ++ s) := by
    funext s; simp [LinearMap.funLeft_apply, List.append_assoc]
  rw [e1] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q ++ w, hR _ _ _ hq, ?_⟩
  funext s; simp [LinearMap.funLeft_apply, List.append_assoc]

variable [IsStrictTotalOrder (List A) r]

/-- The derivatives at the canonical words are linearly independent. -/
theorem linearIndependent_canonSet :
    LinearIndependent K (fun p : canonSet f r => fun s => f (p.1 ++ s)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨j, hj, hjt⟩ := exists_top_of_trichotomous (R := fun a b : canonSet f r => r a.1 b.1)
    (fun a b c h1 h2 => _root_.trans h1 h2)
    (fun a b => by
      rcases trichotomous_of r a.1 b.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h))
    (s.filter fun i => g i ≠ 0) ⟨i, by simp [hi, hne]⟩
  rw [Finset.mem_filter] at hj
  apply j.2
  rw [← Finset.add_sum_erase s _ hj.1] at hg
  have hmem : ∑ x ∈ s.erase j, g x • (fun s => f (x.1 ++ s)) ∈
      span K ((fun q s => f (q ++ s)) '' {q | r q j.1}) := by
    refine Submodule.sum_mem _ fun k hk => ?_
    by_cases hgk : g k = 0
    · rw [hgk, zero_smul]; exact zero_mem _
    · refine smul_mem _ _ (subset_span ⟨k.1, ?_, rfl⟩)
      exact hjt k (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hk, hgk⟩)
        (Finset.ne_of_mem_erase hk)
  have : (fun s => f (j.1 ++ s)) = -(g j)⁻¹ • ∑ x ∈ s.erase j, g x • (fun s => f (x.1 ++ s)) := by
    have h2 : g j • (fun s => f (j.1 ++ s)) = -∑ x ∈ s.erase j, g x • (fun s => f (x.1 ++ s)) :=
      eq_neg_of_add_eq_zero_left hg
    rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hj.2, one_smul]
  rw [this]
  exact smul_mem _ _ hmem

/-- Spanning (under well-foundedness of `r` on the prefixes with nonzero derivative): every
derivative lies in the span of the derivatives at canonical words no later than it. -/
theorem deriv_mem_span_canonSet (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q)
    (q : List A) : (fun s => f (q ++ s)) ∈
      span K ((fun p s => f (p ++ s)) '' {p | p ∈ canonSet f r ∧ (p = q ∨ r p q)}) := by
  refine WellFounded.induction hwf (C := fun q => (fun s => f (q ++ s)) ∈
    span K ((fun p s => f (p ++ s)) '' {p | p ∈ canonSet f r ∧ (p = q ∨ r p q)})) q ?_
  intro q ih
  by_cases hq : q ∈ canonSet f r
  · exact subset_span ⟨q, ⟨hq, Or.inl rfl⟩, rfl⟩
  by_cases h0 : (fun s => f (q ++ s)) = 0
  · rw [h0]; exact zero_mem _
  rw [mem_canonSet, not_not] at hq
  refine (span_le.2 ?_) hq
  rintro _ ⟨p, hp, rfl⟩
  by_cases hp0 : (fun s => f (p ++ s)) = 0
  · show (fun s => f (p ++ s)) ∈ _
    rw [hp0]; exact zero_mem _
  refine span_mono (Set.image_mono ?_) (ih p ⟨hp0, hp⟩)
  rintro x ⟨hxS, hx | hx⟩
  · exact ⟨hxS, Or.inr (hx ▸ hp)⟩
  · exact ⟨hxS, Or.inr (_root_.trans hx hp)⟩

/-- The derivatives at the canonical words, as vectors of the span of all derivatives. -/
def canonVec (p : canonSet f r) : span K (Set.range fun p (s : List A) => f (p ++ s)) :=
  ⟨fun s => f (p.1 ++ s), subset_span ⟨p.1, rfl⟩⟩

/-- The derivatives at the canonical words are linearly independent. -/
theorem linearIndependent_canonVec : LinearIndependent K (canonVec (f := f) (r := r)) :=
  LinearIndependent.of_comp (span K _).subtype linearIndependent_canonSet

/-- For finite Hankel rank the canonical words form a finite set. -/
theorem canonSet_finite
    (hfin : FiniteDimensional K (span K (Set.range fun p (s : List A) => f (p ++ s)))) :
    (canonSet f r).Finite := by
  have := linearIndependent_canonVec (f := f) (r := r)
  exact Set.finite_coe_iff.1 this.finite

/-- Under well-foundedness the canonical derivatives span all derivatives. -/
theorem span_canonSet_eq (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q) :
    span K ((fun p (s : List A) => f (p ++ s)) '' canonSet f r) =
      span K (Set.range fun p (s : List A) => f (p ++ s)) := by
  apply le_antisymm
  · exact span_mono (Set.image_subset_range _ _)
  · rw [span_le]
    rintro _ ⟨q, rfl⟩
    exact span_mono (Set.image_mono (s := {p | p ∈ canonSet f r ∧ (p = q ∨ r p q)})
      fun x hx => hx.1) (deriv_mem_span_canonSet hwf q)

omit [IsStrictTotalOrder (List A) r] in
/-- A prefix-closed finite set: every member is shorter than the number of members. -/
theorem length_lt_ncard_canonSet (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hfin : (canonSet f r).Finite) {p : List A} (hp : p ∈ canonSet f r) :
    p.length < (canonSet f r).ncard := by
  classical
  let F := (Finset.range (p.length + 1)).image fun i => p.take i
  have hF : (F : Set (List A)) ⊆ canonSet f r := by
    intro q hq
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hq
    obtain ⟨i, -, rfl⟩ := hq
    exact mem_canonSet_of_append hR (by rwa [List.take_append_drop])
  have hcard : F.card = p.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := congrArg List.length hij
    simp only [List.length_take] at this
    omega
  have := Set.ncard_le_ncard hF hfin
  rw [Set.ncard_coe_finset, hcard] at this
  omega

end CanonSet

end SkewFields
