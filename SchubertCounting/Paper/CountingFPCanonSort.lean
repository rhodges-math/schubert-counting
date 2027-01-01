module

public import SchubertCounting.Paper.CountingFPCanonRun

/-!
# Sorting the canonical words

The canonical words of the full canonical form come from the rounds in the order of their candidate
numbers; the full canonical representation lists them increasingly. The rank of a word is the number
of words before it (`Counting.CanonFP.rkB`), and slot `j` holds the word of rank `j`
(`Counting.CanonFP.sIdxB`). For a strict total order the ranks are a permutation and the slots
increase (`Counting.CanonFP.lt_sIdxB`). On codes, the comparison is that of the word codes
(`Counting.CanonFP.ltS`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

section Rank

variable (lt : ℕ → ℕ → Bool) (n : ℕ)

/-- The rank of index `i` among the indices below `n`: the number of indices before it. -/
def rkB (i : ℕ) : ℕ := cntB (fun i' => lt i' i) n

/-- The index of rank `j`. -/
def sIdxB (j : ℕ) : ℕ := firstIdx (fun i => rkB lt n i = j) n

variable {lt n}

/-- A strict total order on the indices below `n`. -/
structure IsOrderB (lt : ℕ → ℕ → Bool) (n : ℕ) : Prop where
  irrefl : ∀ i < n, lt i i = false
  trans : ∀ a < n, ∀ b < n, ∀ c < n, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a < n, ∀ b < n, a ≠ b → lt a b = true ∨ lt b a = true

/-- An index lies in the filter of `range n` by `p` exactly when it is below `n` and satisfies `p`.
-/
theorem mem_filter_cnt {p : ℕ → Bool} {i : ℕ} :
    i ∈ (Finset.range n).filter (fun i' => p i' = true) ↔ i < n ∧ p i = true := by simp

/-- Ranks are below `n`. -/
theorem rkB_lt (h : IsOrderB lt n) {i : ℕ} (hi : i < n) : rkB lt n i < n := by
  unfold rkB cntB
  refine (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs => ?_⟩).trans_eq
    (Finset.card_range n)
  have := mem_filter_cnt.1 (hs (Finset.mem_range.2 hi))
  rw [h.irrefl i hi] at this
  exact Bool.false_ne_true this.2

/-- Ranks increase along the order. -/
theorem rkB_lt_rkB (h : IsOrderB lt n) {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (hlt : lt i i' = true) : rkB lt n i < rkB lt n i' := by
  unfold rkB cntB
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hs => ?_⟩
  · obtain ⟨han, hai⟩ := mem_filter_cnt.1 ha
    exact mem_filter_cnt.2 ⟨han, h.trans a han i hi i' hi' hai hlt⟩
  · have := mem_filter_cnt.1 (hs (mem_filter_cnt.2 ⟨hi, hlt⟩))
    rw [h.irrefl i hi] at this
    exact Bool.false_ne_true this.2

/-- Ranks are injective. -/
theorem rkB_inj (h : IsOrderB lt n) {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (e : rkB lt n i = rkB lt n i') : i = i' := by
  by_contra hne
  rcases h.total i hi i' hi' hne with h1 | h1
  · exact (rkB_lt_rkB h hi hi' h1).ne e
  · exact (rkB_lt_rkB h hi' hi h1).ne e.symm

/-- **Every rank below `n` is taken**, by the index `sIdxB`. -/
theorem sIdxB_spec (h : IsOrderB lt n) {j : ℕ} (hj : j < n) :
    sIdxB lt n j < n ∧ rkB lt n (sIdxB lt n j) = j := by
  obtain ⟨i, hi, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range n)
    (t := Finset.range n) (fun i _ => rkB lt n i)
    (fun i hi => Finset.mem_range.2 (rkB_lt h (Finset.mem_range.1 hi)))
    (fun a b ha hb e => rkB_inj h (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e) le_rfl j
    (Finset.mem_range.2 hj)
  have hlt : sIdxB lt n j < n := firstIdx_lt_iff.2 ⟨i, Finset.mem_range.1 hi, e.symm⟩
  exact ⟨hlt, firstIdx_spec hlt⟩

/-- The index of the rank of `i` is `i`. -/
theorem sIdxB_rkB (h : IsOrderB lt n) {i : ℕ} (hi : i < n) : sIdxB lt n (rkB lt n i) = i := by
  have := sIdxB_spec h (rkB_lt h hi)
  exact rkB_inj h this.1 hi this.2

/-- **The slots increase.** -/
theorem lt_sIdxB (h : IsOrderB lt n) {j j' : ℕ} (hj : j < j') (hj' : j' < n) :
    lt (sIdxB lt n j) (sIdxB lt n j') = true := by
  have s1 := sIdxB_spec h (hj.trans hj')
  have s2 := sIdxB_spec h hj'
  have hne : sIdxB lt n j ≠ sIdxB lt n j' := fun e => by
    have := congrArg (rkB lt n) e
    rw [s1.2, s2.2] at this
    omega
  rcases h.total _ s1.1 _ s2.1 hne with h1 | h1
  · exact h1
  · have := rkB_lt_rkB h s2.1 s1.1 h1
    rw [s1.2, s2.2] at this
    omega

end Rank

/-! ### On codes -/

/-- The comparison of words `i'` and `i` of a list code. -/
def ltS (cmp : WordCmp) (g D : ℕ) (c : List Bool) (i' i : ℕ) : Bool :=
  cmp g D (wordAt g D c i') (wordAt g D c i)

/-- The words of a list code, sorted, in `D` slots. -/
def wordsS (cmp : WordCmp) (g D : ℕ) (c : List Bool) : List Bool :=
  (List.range D).flatMap fun j =>
    if j < uval c then wordAt g D c (sIdxB (ltS cmp g D c) (uval c) j) else emptyW g D

section Words

variable {g D : ℕ} {cmp : WordCmp} {r : List (Fin g × Bool) → List (Fin g × Bool) → Prop}
  [IsStrictTotalOrder (List (Fin g × Bool)) r]

/-- On a list code without repetitions, the comparison is a strict total order. -/
theorem isOrderB_ltS {T : List (List (Fin g × Bool))} (hnd : T.Nodup) (hT : T.length ≤ D)
    (hTl : ∀ q ∈ T, q.length ≤ D)
    (hcmp : ∀ u v : List (Fin g × Bool), u.length ≤ D → v.length ≤ D →
      (cmp g D (wordCode g D u) (wordCode g D v) = true ↔ r u v)) :
    IsOrderB (ltS cmp g D (listCode g D T)) T.length := by
  have hw : ∀ i (hi : i < T.length), wordAt g D (listCode g D T) i = wordCode g D T[i] :=
    fun i hi => by
    rw [wordAt_listCode T hT (by omega), List.getD_eq_getElem _ _ hi]
  have hlt : ∀ i (hi : i < T.length) i' (hi' : i' < T.length),
      ltS cmp g D (listCode g D T) i i' = true ↔ r T[i] T[i'] := fun i hi i' hi' => by
    rw [ltS, hw i hi, hw i' hi', hcmp _ _ (hTl _ (List.getElem_mem hi))
      (hTl _ (List.getElem_mem hi'))]
  refine ⟨fun i hi => ?_, fun a ha b hb c hc h1 h2 => ?_, fun a ha b hb hne => ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, hlt i hi i hi]
    exact irrefl _
  · rw [hlt a ha c hc]
    exact _root_.trans ((hlt a ha b hb).1 h1) ((hlt b hb c hc).1 h2)
  · rw [hlt a ha b hb, hlt b hb a ha]
    rcases trichotomous_of r T[a] T[b] with h | h | h
    · exact Or.inl h
    · exact absurd ((hnd.getElem_inj_iff).1 h) hne
    · exact Or.inr h

end Words

end CanonFP

end Counting
