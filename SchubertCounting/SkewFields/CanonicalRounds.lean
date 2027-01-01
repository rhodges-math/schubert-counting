module

public import SchubertCounting.SkewFields.CanonicalSet
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Order.WellFoundedSet

/-! # Rounds of the canonical-form computation

The canonical form is computed by selecting the canonical words among the words of lengths at most
`j`, beginning at `j = 0`; for the next bound, one sorts the empty word and all one-letter
extensions of the retained words, and again keeps the first independent rows. This file proves the
three facts behind it, for the first independent derivatives `SkewFields.canonUpTo f r k` among the
words of length at most `k`:

* (a) `SkewFields.canonUpTo_succ_cases`: a word selected at bound `k + 1` is empty or a
  one-letter extension of a word selected at bound `k`;
* (b) `SkewFields.mem_firstIndep_iff_canonUpTo`: on any candidate list sorted by the order,
  containing the words selected at bound `k` and consisting of words of length at most `k`, the
  first independent members are exactly these words; this rests on the spanning property within
  bound `k` (`SkewFields.deriv_mem_span_canonUpTo`), for finitely many letters;
* (c) `SkewFields.canonUpTo_eq_canonSet`: once `k + 1` is at least the number of canonical
  words, the selection at bound `k` is the full set of canonical words.
-/

@[expose] public section

namespace SkewFields

open Submodule

variable {A K : Type*} [Field K] {f : List A → K} {r : List A → List A → Prop}

variable (f r) in
/-- The first independent derivatives among the words of length at most `k`. -/
def canonUpTo (k : ℕ) : Set (List A) :=
  {p | p.length ≤ k ∧ (fun s => f (p ++ s)) ∉
    span K ((fun q s => f (q ++ s)) '' {q | q.length ≤ k ∧ r q p})}

omit [Field K] in
/-- Precomposing a derivative with left concatenation by `w` gives the derivative at `q ++ w`. -/
theorem funLeft_append_deriv {K : Type*} [Field K] (f : List A → K) (q w : List A) :
    LinearMap.funLeft K K (fun s => w ++ s) (fun s => f (q ++ s)) = fun s => f (q ++ w ++ s) := by
  funext s; simp [LinearMap.funLeft_apply, List.append_assoc]

/-- A dependence of derivatives persists after appending a common word. -/
theorem deriv_append_mem_span {q w : List A} {X : Set (List A)}
    (h : (fun s => f (q ++ s)) ∈ span K ((fun q s => f (q ++ s)) '' X)) :
    (fun s => f (q ++ w ++ s)) ∈ span K ((fun q s => f (q ++ s)) '' ((· ++ w) '' X)) := by
  have hm := Submodule.mem_map_of_mem (f := LinearMap.funLeft K K (fun s => w ++ s)) h
  rw [Submodule.map_span] at hm
  have e : (LinearMap.funLeft K K (fun s => w ++ s)) '' ((fun q s => f (q ++ s)) '' X) =
      (fun q s => f (q ++ s)) '' ((· ++ w) '' X) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun q _ => funLeft_append_deriv f q w
  rw [e, funLeft_append_deriv] at hm
  exact hm

/-- (a): a word selected at bound `k + 1` is empty or extends a word selected at bound `k`. -/
theorem canonUpTo_succ_cases (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) {k : ℕ} {p : List A}
    (hp : p ∈ canonUpTo f r (k + 1)) :
    p = [] ∨ ∃ q ∈ canonUpTo f r k, ∃ ℓ, p = q ++ [ℓ] := by
  rcases eq_or_ne p [] with h | hne
  · exact Or.inl h
  refine Or.inr ⟨p.dropLast, ⟨?_, fun hq => ?_⟩, p.getLast hne,
    (List.dropLast_append_getLast hne).symm⟩
  · have := hp.1; simp only [List.length_dropLast]; omega
  · apply hp.2
    have := deriv_append_mem_span (w := [p.getLast hne]) hq
    rw [List.dropLast_append_getLast hne] at this
    refine span_mono (Set.image_mono ?_) this
    rintro _ ⟨q, ⟨hql, hqr⟩, rfl⟩
    refine ⟨by simp; omega, ?_⟩
    have := hR _ _ [p.getLast hne] hqr
    rwa [List.dropLast_append_getLast hne] at this

variable [IsStrictTotalOrder (List A) r]

/-- Spanning within bound `k`: every derivative at a word of length at most `k` lies in the span
of the derivatives at the selected words no later than it. -/
theorem deriv_mem_span_canonUpTo [Finite A] {k : ℕ} {q : List A} (hq : q.length ≤ k) :
    (fun s => f (q ++ s)) ∈
      span K ((fun p s => f (p ++ s)) '' {p | p ∈ canonUpTo f r k ∧ (p = q ∨ r p q)}) := by
  have hwf : {l : List A | l.length ≤ k}.WellFoundedOn r :=
    (List.finite_length_le A k).wellFoundedOn
  refine hwf.induction (P := fun q => (fun s => f (q ++ s)) ∈
    span K ((fun p s => f (p ++ s)) '' {p | p ∈ canonUpTo f r k ∧ (p = q ∨ r p q)})) hq ?_
  intro y hy ih
  by_cases hsel : y ∈ canonUpTo f r k
  · exact subset_span ⟨y, ⟨hsel, Or.inl rfl⟩, rfl⟩
  have hdep : (fun s => f (y ++ s)) ∈
      span K ((fun q s => f (q ++ s)) '' {q | q.length ≤ k ∧ r q y}) := by
    by_contra hc; exact hsel ⟨hy, hc⟩
  refine (span_le.2 ?_) hdep
  rintro _ ⟨z, ⟨hz, hzy⟩, rfl⟩
  refine span_mono (Set.image_mono ?_) (ih z hz hzy)
  rintro x ⟨hxS, hx | hx⟩
  · exact ⟨hxS, Or.inr (hx ▸ hzy)⟩
  · exact ⟨hxS, Or.inr (_root_.trans hx hzy)⟩

/-- (b): on a sorted candidate list containing the selected words of bound `k`, of words of
length at most `k`, the first independent members are exactly the selected words. -/
theorem mem_firstIndep_iff_canonUpTo [Finite A] {k : ℕ} {C : List (List A)}
    (hs : C.Pairwise r) (hsub : ∀ p ∈ canonUpTo f r k, p ∈ C) (hlen : ∀ q ∈ C, q.length ≤ k)
    (x : List A) :
    x ∈ firstIndep (fun q s => f (q ++ s)) (⊥ : Submodule K (List A → K)) C ↔
      x ∈ canonUpTo f r k := by
  rw [mem_firstIndep_iff _ (fun a b h => asymm_of r h) _ hs, bot_sup_eq]
  constructor
  · rintro ⟨hxC, hx⟩
    refine ⟨hlen x hxC, fun hmem => hx ?_⟩
    refine (span_le.2 ?_) hmem
    rintro _ ⟨q, ⟨hq, hqx⟩, rfl⟩
    refine span_mono (Set.image_mono ?_) (deriv_mem_span_canonUpTo (r := r) hq)
    rintro y ⟨hyS, hy | hy⟩
    · exact ⟨hsub y hyS, hy ▸ hqx⟩
    · exact ⟨hsub y hyS, _root_.trans hy hqx⟩
  · intro hx
    refine ⟨hsub x hx, fun hmem => hx.2 ?_⟩
    have hsub' : {y | y ∈ C ∧ r y x} ⊆ {q | q.length ≤ k ∧ r q x} :=
      fun y hy => ⟨hlen y hy.1, hy.2⟩
    exact span_mono (Set.image_mono hsub') hmem

/-- (c): once `k + 1` reaches the number of canonical words, the selection at bound `k` is the
set of canonical words (under well-foundedness on prefixes with nonzero derivative). -/
theorem canonUpTo_eq_canonSet (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q)
    (hfin : (canonSet f r).Finite) {k : ℕ} (hk : (canonSet f r).ncard ≤ k + 1) :
    canonUpTo f r k = canonSet f r := by
  have hlenS : ∀ p ∈ canonSet f r, p.length ≤ k := fun p hp => by
    have := length_lt_ncard_canonSet hR hfin hp; omega
  ext p
  constructor
  · rintro ⟨hpk, hp⟩
    by_contra hpS
    apply hp
    have := deriv_mem_span_canonSet hwf p
    refine span_mono (Set.image_mono ?_) this
    rintro q ⟨hqS, rfl | hq⟩
    · exact absurd hqS hpS
    · exact ⟨hlenS q hqS, hq⟩
  · intro hp
    have hp' : (fun s => f (p ++ s)) ∉ span K ((fun q s => f (q ++ s)) '' {q | r q p}) := hp
    refine ⟨hlenS p hp, fun hmem => hp' (span_mono ?_ hmem)⟩
    exact Set.image_mono (s := {q | q.length ≤ k ∧ r q p}) (t := {q | r q p})
      fun q hq => hq.2

end SkewFields
