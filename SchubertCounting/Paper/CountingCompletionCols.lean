module

public import SchubertCounting.SkewFields.CanonicalCompute
public import SchubertCounting.SkewFields.CanonicalSet

/-!
# The first independent suffix columns

Form the direct sum of the given representations and use a common suffix `s` to obtain the
stacked column `col s` of all `M_s β`. The words with nonzero column are well ordered by `≺`.
Take the first independent suffix columns in order `≺` (`Counting.firstCols`). Since `col (ℓ s)`
is a fixed linear image of `col s` and `≺` is preserved by prepending a letter, a discarded
dependence persists on prepending any common letter, so the chosen suffixes are closed under
deleting their first letter (`Counting.mem_firstCols_of_cons`) and have lengths below their
number, which is at most the total dimension (`Counting.length_lt_ncard_firstCols`). Every column
lies in the span of the chosen columns no later than it (`Counting.col_mem_span_firstCols`).

As in the full canonical form algorithm the list is computed by successive length bounds, prepending
letters to the previous list and including `ε` (`Counting.colRounds`); the facts (a) and (b) of
the rounds are `Counting.colUpTo_succ_cases` and `Counting.mem_firstIndep_iff_colUpTo`.
-/

@[expose] public section

namespace Counting

open Submodule SkewFields

variable {A K W : Type*} [Field K] [AddCommGroup W] [Module K W]

section Spec

variable (col : List A → W) (r : List A → List A → Prop)

variable (K) in
/-- The first independent suffix columns: `s` such that `col s` is not in the span of the columns
of all earlier words. -/
def firstCols : Set (List A) := {s | col s ∉ span K (col '' {t | r t s})}

variable (K) in
/-- The first independent suffix columns among the words of length at most `k`. -/
def colUpTo (k : ℕ) : Set (List A) :=
  {s | s.length ≤ k ∧ col s ∉ span K (col '' {t | t.length ≤ k ∧ r t s})}

variable {col r}

/-- A dependence of columns persists after prepending a common letter. -/
theorem col_cons_mem_span {L : A → W →ₗ[K] W} (hcol : ∀ ℓ s, col (ℓ :: s) = L ℓ (col s))
    {s : List A} {X : Set (List A)} (h : col s ∈ span K (col '' X)) (ℓ : A) :
    col (ℓ :: s) ∈ span K (col '' ((ℓ :: ·) '' X)) := by
  have hm := Submodule.mem_map_of_mem (f := L ℓ) h
  rw [Submodule.map_span, Set.image_image, ← hcol] at hm
  rwa [Set.image_image, show (fun t => col (ℓ :: t)) = fun t => L ℓ (col t) from
    funext fun t => hcol ℓ t]

/-- The chosen suffixes are closed under deleting the first letter. -/
theorem mem_firstCols_of_cons {L : A → W →ₗ[K] W} (hcol : ∀ ℓ s, col (ℓ :: s) = L ℓ (col s))
    (hL : ∀ u v w, r u v → r (w ++ u) (w ++ v)) {ℓ : A} {s : List A}
    (h : ℓ :: s ∈ firstCols K col r) : s ∈ firstCols K col r := by
  intro hs
  apply h
  refine span_mono (Set.image_mono ?_) (col_cons_mem_span hcol hs ℓ)
  rintro _ ⟨t, ht, rfl⟩
  exact hL t s [ℓ] ht

variable [IsStrictTotalOrder (List A) r]

/-- The chosen columns are linearly independent. -/
theorem linearIndependent_firstCols :
    LinearIndependent K (fun s : firstCols K col r => col s.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨j, hj, hjt⟩ := exists_top_of_trichotomous (R := fun a b : firstCols K col r => r a.1 b.1)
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
  have hmem : ∑ x ∈ s.erase j, g x • col x.1 ∈ span K (col '' {t | r t j.1}) := by
    refine Submodule.sum_mem _ fun k hk => ?_
    by_cases hgk : g k = 0
    · rw [hgk, zero_smul]; exact zero_mem _
    · refine smul_mem _ _ (subset_span ⟨k.1, ?_, rfl⟩)
      exact hjt k (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hk, hgk⟩)
        (Finset.ne_of_mem_erase hk)
  have : col j.1 = -(g j)⁻¹ • ∑ x ∈ s.erase j, g x • col x.1 := by
    have h2 : g j • col j.1 = -∑ x ∈ s.erase j, g x • col x.1 :=
      eq_neg_of_add_eq_zero_left hg
    rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hj.2, one_smul]
  rw [this]
  exact smul_mem _ _ hmem

/-- **Spanning** (well-foundedness of `≺` on the words with nonzero column): every column lies in
the span of the chosen columns no later than it. -/
theorem col_mem_span_firstCols (hwf : WellFounded fun s t => col s ≠ 0 ∧ r s t) (s : List A) :
    col s ∈ span K (col '' {t | t ∈ firstCols K col r ∧ (t = s ∨ r t s)}) := by
  refine WellFounded.induction hwf (C := fun s => col s ∈
    span K (col '' {t | t ∈ firstCols K col r ∧ (t = s ∨ r t s)})) s ?_
  intro s ih
  by_cases hs : s ∈ firstCols K col r
  · exact subset_span ⟨s, ⟨hs, Or.inl rfl⟩, rfl⟩
  by_cases h0 : col s = 0
  · rw [h0]; exact zero_mem _
  simp only [firstCols, Set.mem_ofPred_eq, not_not] at hs
  refine (span_le.2 ?_) hs
  rintro _ ⟨t, ht, rfl⟩
  by_cases ht0 : col t = 0
  · show col t ∈ _
    rw [ht0]; exact zero_mem _
  refine span_mono (Set.image_mono ?_) (ih t ⟨ht0, ht⟩)
  rintro x ⟨hxS, hx | hx⟩
  · exact ⟨hxS, Or.inr (hx ▸ ht)⟩
  · exact ⟨hxS, Or.inr (_root_.trans hx ht)⟩

omit [IsStrictTotalOrder (List A) r] in
/-- The chosen suffixes are shorter than their number. -/
theorem length_lt_ncard_firstCols {L : A → W →ₗ[K] W} (hcol : ∀ ℓ s, col (ℓ :: s) = L ℓ (col s))
    (hL : ∀ u v w, r u v → r (w ++ u) (w ++ v)) (hfin : (firstCols K col r).Finite) {s : List A}
    (hs : s ∈ firstCols K col r) : s.length < (firstCols K col r).ncard := by
  classical
  have hdrop : ∀ i, s.drop i ∈ firstCols K col r := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      rcases h : s.drop i with _ | ⟨ℓ, t⟩
      · rw [← List.drop_drop, h]; simpa [h] using ih
      · rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
        exact mem_firstCols_of_cons hcol hL (h ▸ ih)
  let F := (Finset.range (s.length + 1)).image fun i => s.drop i
  have hF : (F : Set (List A)) ⊆ firstCols K col r := by
    intro q hq
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hq
    obtain ⟨i, -, rfl⟩ := hq
    exact hdrop i
  have hcard : F.card = s.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := congrArg List.length hij
    simp only [List.length_drop] at this
    omega
  have := Set.ncard_le_ncard hF hfin
  rw [Set.ncard_coe_finset, hcard] at this
  omega

omit [IsStrictTotalOrder (List A) r] in
/-- (a): a suffix chosen at bound `k + 1` is empty or prepends a letter to one chosen at `k`. -/
theorem colUpTo_succ_cases {L : A → W →ₗ[K] W} (hcol : ∀ ℓ s, col (ℓ :: s) = L ℓ (col s))
    (hL : ∀ u v w, r u v → r (w ++ u) (w ++ v)) {k : ℕ} {s : List A}
    (hs : s ∈ colUpTo K col r (k + 1)) : s = [] ∨ ∃ t ∈ colUpTo K col r k, ∃ ℓ, s = ℓ :: t := by
  rcases s with _ | ⟨ℓ, t⟩
  · exact Or.inl rfl
  refine Or.inr ⟨t, ⟨?_, fun ht => ?_⟩, ℓ, rfl⟩
  · have := hs.1; simp only [List.length_cons] at this; omega
  · apply hs.2
    refine span_mono (Set.image_mono ?_) (col_cons_mem_span hcol ht ℓ)
    rintro _ ⟨u, ⟨hul, hur⟩, rfl⟩
    exact ⟨by simp; omega, hL u t [ℓ] hur⟩

/-- Spanning within bound `k`. -/
theorem col_mem_span_colUpTo [Finite A] {k : ℕ} {q : List A} (hq : q.length ≤ k) :
    col q ∈ span K (col '' {p | p ∈ colUpTo K col r k ∧ (p = q ∨ r p q)}) := by
  have hwf : {l : List A | l.length ≤ k}.WellFoundedOn r :=
    (List.finite_length_le A k).wellFoundedOn
  refine hwf.induction (P := fun q => col q ∈
    span K (col '' {p | p ∈ colUpTo K col r k ∧ (p = q ∨ r p q)})) hq ?_
  intro y hy ih
  by_cases hsel : y ∈ colUpTo K col r k
  · exact subset_span ⟨y, ⟨hsel, Or.inl rfl⟩, rfl⟩
  have hdep : col y ∈ span K (col '' {q | q.length ≤ k ∧ r q y}) := by
    by_contra hc; exact hsel ⟨hy, hc⟩
  refine (span_le.2 ?_) hdep
  rintro _ ⟨z, ⟨hz, hzy⟩, rfl⟩
  refine span_mono (Set.image_mono ?_) (ih z hz hzy)
  rintro x ⟨hxS, hx | hx⟩
  · exact ⟨hxS, Or.inr (hx ▸ hzy)⟩
  · exact ⟨hxS, Or.inr (_root_.trans hx hzy)⟩

/-- (b): on a sorted candidate list containing the suffixes chosen at bound `k`, of words of
length at most `k`, the first independent members are exactly the chosen suffixes. -/
theorem mem_firstIndep_iff_colUpTo [Finite A] {k : ℕ} {C : List (List A)}
    (hs : C.Pairwise r) (hsub : ∀ p ∈ colUpTo K col r k, p ∈ C) (hlen : ∀ q ∈ C, q.length ≤ k)
    (x : List A) :
    x ∈ firstIndep col (⊥ : Submodule K W) C ↔ x ∈ colUpTo K col r k := by
  rw [mem_firstIndep_iff _ (fun a b h => asymm_of r h) _ hs, bot_sup_eq]
  constructor
  · rintro ⟨hxC, hx⟩
    refine ⟨hlen x hxC, fun hmem => hx ?_⟩
    refine (span_le.2 ?_) hmem
    rintro _ ⟨q, ⟨hq, hqx⟩, rfl⟩
    refine span_mono (Set.image_mono ?_) (col_mem_span_colUpTo (r := r) hq)
    rintro y ⟨hyS, hy | hy⟩
    · exact ⟨hsub y hyS, hy ▸ hqx⟩
    · exact ⟨hsub y hyS, _root_.trans hy hqx⟩
  · intro hx
    refine ⟨hsub x hx, fun hmem => hx.2 ?_⟩
    have hsub' : {y | y ∈ C ∧ r y x} ⊆ {q | q.length ≤ k ∧ r q x} :=
      fun y hy => ⟨hlen y hy.1, hy.2⟩
    exact span_mono (Set.image_mono hsub') hmem

end Spec

section Algorithm

variable [DecidableEq K] [DecidableEq A] (letters : List A)
  (r : List A → List A → Prop) [DecidableRel r]

/-- The candidates of the next round: the empty word and the words obtained by prepending a letter
to a chosen suffix, without repetitions, sorted by the order. -/
def colCands (T : List (List A)) : List (List A) :=
  List.mergeSort (([] :: T.flatMap fun s => letters.map fun ℓ => ℓ :: s).dedup)
    (fun a b => decide (a = b ∨ r a b))

/-- **The suffix rounds**: the first independent columns among the candidates of each round. -/
def colRounds {m : ℕ} (vec : List A → Fin m → K) : ℕ → List (List A)
  | 0 => (greedy (fun q => (vec q, ())) [] [[]]).2
  | k + 1 => (greedy (fun q => (vec q, ())) [] (colCands letters r (colRounds vec k))).2

variable {letters r}

omit [DecidableEq K] in
/-- The candidates of the next round are the empty word and the words `ℓ s` with `s` chosen and `ℓ`
a letter. -/
theorem mem_colCands {T : List (List A)} {x : List A} :
    x ∈ colCands letters r T ↔ x = [] ∨ ∃ s ∈ T, ∃ ℓ ∈ letters, x = ℓ :: s := by
  simp only [colCands, List.mem_mergeSort, List.mem_dedup, List.mem_cons, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro (rfl | ⟨s, hs, ℓ, hℓ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, ℓ, hℓ, rfl⟩
  · rintro (rfl | ⟨s, hs, ℓ, hℓ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, ℓ, hℓ, rfl⟩

omit [DecidableEq K] in
/-- The candidates of a round are strictly increasing in the order. -/
theorem pairwise_colCands [IsStrictTotalOrder (List A) r] (T : List (List A)) :
    (colCands letters r T).Pairwise r := by
  have hs := List.pairwise_mergeSort (le := fun a b => decide (a = b ∨ r a b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      rcases hab with rfl | hab
      · exact hbc
      rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (_root_.trans hab hbc))
    (fun a b => by
      rcases trichotomous_of r a b with h | h | h <;> simp [h])
    (([] :: T.flatMap fun s => letters.map fun ℓ => ℓ :: s).dedup)
  have hn : (colCands letters r T).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
  refine (hs.and hn).imp fun {a b} h => ?_
  obtain ⟨h1, h2⟩ := h
  simp only [decide_eq_true_eq] at h1
  exact h1.resolve_left h2

end Algorithm

end Counting
