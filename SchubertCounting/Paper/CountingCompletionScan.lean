module

public import SchubertCounting.Paper.CountingCompletionCanon
public import SchubertCounting.SkewFields.CanonicalCompute

/-!
# The retained prefixes by rounds

For a set `C` of prefixes, `Counting.RetainSpec C X` says that `X` is the result of the retention
retention rule run on `C` only: in increasing order, `p ∈ C` is retained when its
prescribed row is independent of `V` and the earlier members of `X` after restriction to `D_p`
(`Counting.RowIndep`). The rule on all prefixes (`Counting.IsRetained`) is the case `C = univ`.

* `Counting.retainScan`: one pass of the rule over a sorted list of candidates, for any test of
  the independence; `Counting.retainScan_spec` (it satisfies `RetainSpec`).
* `Counting.retainSpec_unique`: if `X` is the rule on `C'` and `Y` the rule on `C ⊇ C'` with
  `Y ⊆ C'`, then `X = Y`. Removing dependent earlier words preserves the dependences, because their
  domains contain the current domain.
* `Counting.retainSpec_succ_subset`: an omitted extension has a dependence on `V` and earlier words
  within the new bound, by extending the dependence of its parent.
* `Counting.retainRounds`: the rounds `j = 0, 1, …`, testing at bound `j + 1` the empty word and
  the one-letter right extensions of the prefixes retained at bound `j`, in order;
  `Counting.retainRounds_spec` (the rule on the words of length at most `j`).
-/

@[expose] public section

namespace Counting

open SkewFields

variable {A k : Type*} [Field k] {ρ : List A → ℤ} {r : List A → List A → Prop} {δ : ℤ}
  {f : List A → k} {V : Submodule k (List A → k)}

variable (ρ δ f V) in
/-- The prescribed row at `p` is independent of `V` and of the rows of `S`, on `D_p`. -/
def RowIndep (S : Set (List A)) (p : List A) : Prop :=
  cutBelow ρ (δ - ρ p) (wordDeriv f p) ∉ (priorSpan f V S).map (cutBelow ρ (δ - ρ p))

variable (ρ r δ f V) in
/-- `X` is the retention rule run on the prefixes in `C`. -/
def RetainSpec (C X : Set (List A)) : Prop :=
  ∀ p, p ∈ X ↔ p ∈ C ∧ RowIndep ρ δ f V {q | r q p ∧ q ∈ X} p

/-- The rule on all prefixes. -/
theorem retainSpec_isRetained (hwf : WellFounded fun q p => (fun s => f (q ++ s)) ≠ 0 ∧ r q p) :
    RetainSpec ρ r δ f V Set.univ {p | IsRetained ρ r δ f V hwf p} := fun p => by
  simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [isRetained_iff]
  simp only [RowIndep]

/-- A prefix with zero derivative is never independent. -/
theorem not_rowIndep_of_zero {S : Set (List A)} {p : List A} (h : (fun s => f (p ++ s)) = 0) :
    ¬ RowIndep ρ δ f V S p := by
  intro hp
  apply hp
  have : wordDeriv f p = 0 := h
  rw [this, map_zero]
  exact Submodule.zero_mem _

/-- **Agreement of the rule on nested candidate sets.** -/
theorem retainSpec_unique (hwf : WellFounded fun q p => (fun s => f (q ++ s)) ≠ 0 ∧ r q p)
    {C C' X Y : Set (List A)} (hX : RetainSpec ρ r δ f V C' X) (hY : RetainSpec ρ r δ f V C Y)
    (hYC : Y ⊆ C') (hCC : C' ⊆ C) : X = Y := by
  ext p
  refine hwf.induction (C := fun p => p ∈ X ↔ p ∈ Y) p fun p ih => ?_
  by_cases h0 : (fun s => f (p ++ s)) = 0
  · rw [hX, hY]
    simp [not_rowIndep_of_zero h0]
  have e : {q | r q p ∧ q ∈ X} = {q | r q p ∧ q ∈ Y} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hq => ?_
    by_cases hq0 : (fun s => f (q ++ s)) = 0
    · rw [hX, hY]
      simp [not_rowIndep_of_zero hq0]
    · exact ih q ⟨hq0, hq⟩
  rw [hX, hY, e]
  by_cases hp : p ∈ C'
  · simp [hp, hCC hp]
  · simp only [hp, false_and, false_iff, not_and]
    intro hpC hR
    exact hp (hYC ((hY p).2 ⟨hpC, hR⟩))

variable [IsTrans (List A) r]

/-- Every row of `C` earlier than `x` lies, on `D_x`, in the span of `V` and the members of `X`
earlier than `x`. -/
theorem cutBelow_deriv_mem_of_spec (hmono : ∀ u v, r u v → ρ u ≤ ρ v) {C X : Set (List A)}
    (hX : RetainSpec ρ r δ f V C X) {q x : List A} (hqC : q ∈ C) (hqx : r q x) :
    cutBelow ρ (δ - ρ x) (wordDeriv f q) ∈
      (priorSpan f V {q' | r q' x ∧ q' ∈ X}).map (cutBelow ρ (δ - ρ x)) := by
  by_cases hq : q ∈ X
  · exact Submodule.mem_map_of_mem
      (Submodule.mem_sup_right (Submodule.subset_span ⟨q, ⟨hqx, hq⟩, rfl⟩))
  · have hq' : ¬ RowIndep ρ δ f V {q' | r q' q ∧ q' ∈ X} q := fun h => hq ((hX q).2 ⟨hqC, h⟩)
    simp only [RowIndep, not_not] at hq'
    obtain ⟨e, he, hee⟩ := Submodule.mem_map.1 hq'
    have hc : δ - ρ x ≤ δ - ρ q := by have := hmono q x hqx; omega
    have hST : {q' | r q' q ∧ q' ∈ X} ⊆ {q' | r q' x ∧ q' ∈ X} :=
      fun q' hq' => ⟨_root_.trans hq'.1 hqx, hq'.2⟩
    refine ⟨e, priorSpan_mono hST he, ?_⟩
    calc cutBelow ρ (δ - ρ x) e = cutBelow ρ (δ - ρ x) (cutBelow ρ (δ - ρ q) e) :=
          (cutBelow_cutBelow ρ hc e).symm
      _ = cutBelow ρ (δ - ρ x) (wordDeriv f q) := by
          rw [hee, cutBelow_cutBelow ρ hc]

/-- **An omitted extension**: if `p ℓ` is retained at the bound `C₂` then `p` is retained at the
bound `C`, when `C ℓ ⊆ C₂`. -/
theorem retainSpec_succ_subset (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v) (hmono : ∀ u v, r u v → ρ u ≤ ρ v)
    (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V) {C C₂ X Y : Set (List A)}
    (hX : RetainSpec ρ r δ f V C X) (hY : RetainSpec ρ r δ f V C₂ Y)
    (hC : ∀ q ∈ C, ∀ ℓ, q ++ [ℓ] ∈ C₂) {p : List A} {ℓ : A} (hpC : p ∈ C)
    (h : p ++ [ℓ] ∈ Y) : p ∈ X := by
  by_contra hp
  have hp' : ¬ RowIndep ρ δ f V {q | r q p ∧ q ∈ X} p := fun h' => hp ((hX p).2 ⟨hpC, h'⟩)
  simp only [RowIndep, not_not] at hp'
  apply ((hY _).1 h).2
  obtain ⟨e, he, hee⟩ := Submodule.mem_map.1 hp'
  have hc : δ - ρ (p ++ [ℓ]) = δ - ρ p - ρ [ℓ] := by rw [hρ]; ring
  have hle : priorSpan f V {q | r q p ∧ q ∈ X} ≤
      (priorSpan f V {q' | q' ∈ C₂ ∧ r q' (p ++ [ℓ])}).comap (letterDeriv ℓ) := by
    refine sup_le (fun v hv => Submodule.mem_sup_left (hV v hv ℓ)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, letterDeriv_wordDeriv]
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨q ++ [ℓ], ⟨hC q (by by_contra hqC; exact hqC ((hX q).1 hq.2).1) ℓ, hR _ _ _ hq.1⟩, rfl⟩)
  have hmem : cutBelow ρ (δ - ρ (p ++ [ℓ])) (wordDeriv f (p ++ [ℓ])) ∈
      (priorSpan f V {q' | q' ∈ C₂ ∧ r q' (p ++ [ℓ])}).map (cutBelow ρ (δ - ρ (p ++ [ℓ]))) := by
    refine ⟨letterDeriv ℓ e, hle he, ?_⟩
    rw [hc, ← cutBelow_letterDeriv_cutBelow ρ hρ, hee, cutBelow_letterDeriv_cutBelow ρ hρ,
      letterDeriv_wordDeriv]
  refine (Submodule.map_le_iff_le_comap.2 ?_) hmem
  refine sup_le (fun v hv => Submodule.mem_map_of_mem (Submodule.mem_sup_left hv)) ?_
  rw [Submodule.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact cutBelow_deriv_mem_of_spec hmono hY hq.1 hq.2

section Scan

variable (test : List (List A) → List A → Bool)

/-- One pass of the rule over a list of candidates: `p` is appended to the prefixes retained so
far when the test passes. -/
def retainScan : List (List A) → List (List A) → List (List A)
  | acc, [] => acc
  | acc, p :: ps => retainScan (if test acc p then acc ++ [p] else acc) ps

variable {test}

omit [IsTrans (List A) r] in
/-- One pass of the rule over a strictly increasing list of candidates, all after the prefixes
retained so far, appends a sublist of the candidates and retains exactly the independent ones. -/
theorem retainScan_aux [IsStrictOrder (List A) r]
    (htest : ∀ acc p, (∀ q ∈ acc, r q p) →
      (test acc p = true ↔ RowIndep ρ δ f V {q | q ∈ acc} p)) :
    ∀ (cs acc : List (List A)), cs.Pairwise r → (∀ q ∈ acc, ∀ c ∈ cs, r q c) →
      (∃ Y, retainScan test acc cs = acc ++ Y ∧ Y.Sublist cs) ∧
      ∀ p ∈ cs, (p ∈ retainScan test acc cs ↔
        RowIndep ρ δ f V {q | r q p ∧ q ∈ retainScan test acc cs} p) := by
  intro cs
  induction cs with
  | nil => intro acc _ _; exact ⟨⟨[], by simp [retainScan], List.Sublist.slnil⟩, by simp⟩
  | cons c cs ih =>
    intro acc hs hacc
    rw [List.pairwise_cons] at hs
    set acc' := if test acc c then acc ++ [c] else acc with hacc'
    have hacc2 : ∀ q ∈ acc', ∀ c' ∈ cs, r q c' := by
      intro q hq c' hc'
      rw [hacc'] at hq
      split_ifs at hq
      · rcases List.mem_append.1 hq with hq | hq
        · exact hacc q hq c' (List.mem_cons_of_mem _ hc')
        · rw [List.mem_singleton.1 hq]; exact hs.1 c' hc'
      · exact hacc q hq c' (List.mem_cons_of_mem _ hc')
    obtain ⟨⟨Y', hR, hY'⟩, hspec⟩ := ih acc' hs.2 hacc2
    have hR' : retainScan test acc (c :: cs) = retainScan test acc' cs := rfl
    have hcnot : c ∉ cs := fun h => irrefl_of r c (hs.1 c h)
    have hcacc : c ∉ acc := fun h => irrefl_of r c (hacc c h c (List.mem_cons_self))
    rw [hR']
    refine ⟨⟨(if test acc c then [c] else []) ++ Y', ?_, ?_⟩, fun p hp => ?_⟩
    · rw [hR, hacc']; split_ifs <;> simp
    · split_ifs
      · exact hY'.cons_cons c
      · exact hY'.cons c
    rcases List.mem_cons.1 hp with rfl | hp
    · have e : {q | r q p ∧ q ∈ retainScan test acc' cs} = {q | q ∈ acc} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hqp, hq⟩
          rw [hR] at hq
          rcases List.mem_append.1 hq with hq | hq
          · rw [hacc'] at hq
            split_ifs at hq
            · rcases List.mem_append.1 hq with hq | hq
              · exact hq
              · rw [List.mem_singleton.1 hq] at hqp; exact absurd hqp (irrefl_of r p)
            · exact hq
          · exact absurd (hs.1 q (hY'.subset hq)) (asymm_of r hqp)
        · intro hq
          refine ⟨hacc q hq p List.mem_cons_self, ?_⟩
          rw [hR, hacc']
          split_ifs <;> simp [hq]
      rw [e, ← htest acc p fun q hq => hacc q hq p List.mem_cons_self, hR, hacc']
      by_cases ht : test acc p = true
      · simp [ht]
      · simp only [ht, Bool.false_eq_true, ite_false, List.mem_append, hcacc, false_or, iff_false]
        exact fun h => hcnot (hY'.subset h)
    · exact hspec p hp

omit [IsTrans (List A) r] in
/-- **One pass of the rule** over a sorted list of candidates computes the rule on these
candidates, for a correct independence test. -/
theorem retainScan_spec [IsStrictOrder (List A) r]
    (htest : ∀ acc p, (∀ q ∈ acc, r q p) →
      (test acc p = true ↔ RowIndep ρ δ f V {q | q ∈ acc} p))
    {cs : List (List A)} (hs : cs.Pairwise r) :
    RetainSpec ρ r δ f V {p | p ∈ cs} {p | p ∈ retainScan test [] cs} ∧
      (retainScan test [] cs).Pairwise r := by
  obtain ⟨⟨Y, hR, hY⟩, hspec⟩ := retainScan_aux htest cs [] hs (by simp)
  rw [List.nil_append] at hR
  refine ⟨fun p => ?_, hR ▸ hs.sublist hY⟩
  by_cases hp : p ∈ cs
  · simp only [Set.mem_ofPred_eq, hp, true_and]
    exact hspec p hp
  · simp only [Set.mem_ofPred_eq, hp, false_and, iff_false]
    rw [hR]
    exact fun h => hp (hY.subset h)

omit [IsTrans (List A) r] in
/-- The rule on a finite set of prefixes exists. -/
theorem exists_retainSpec [IsStrictTotalOrder (List A) r] {C : Set (List A)} (hC : C.Finite) :
    ∃ Y, RetainSpec ρ r δ f V C Y ∧ Y ⊆ C := by
  classical
  obtain ⟨l, hl, hmem⟩ := exists_sorted_list (r := r) hC
  have hCl : C = {p | p ∈ l} := by ext p; exact (hmem p).symm
  obtain ⟨h1, -⟩ := retainScan_spec (ρ := ρ) (δ := δ) (f := f) (V := V)
    (test := fun acc p => decide (RowIndep ρ δ f V {q | q ∈ acc} p)) (fun _ _ _ => by simp) hl
  refine ⟨_, hCl ▸ h1, fun p hp => ?_⟩
  rw [hCl]
  exact ((h1 p).1 hp).1

end Scan

/-- A finite prefix-closed set: every member is shorter than the number of members. -/
theorem length_lt_ncard_of_prefix {S : Set (List A)} (hS : S.Finite)
    (hpre : ∀ p q, p ++ q ∈ S → p ∈ S) {p : List A} (hp : p ∈ S) : p.length < S.ncard := by
  classical
  let F := (Finset.range (p.length + 1)).image fun i => p.take i
  have hF : (F : Set (List A)) ⊆ S := by
    intro q hq
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hq
    obtain ⟨i, -, rfl⟩ := hq
    exact hpre _ (p.drop i) (by rwa [List.take_append_drop])
  have hcard : F.card = p.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := congrArg List.length hij
    simp only [List.length_take] at this
    omega
  have := Set.ncard_le_ncard hF hS
  rw [Set.ncard_coe_finset, hcard] at this
  omega

section Rounds

variable [DecidableEq A] (test : List (List A) → List A → Bool) (letters : List A) [DecidableRel r]

variable (r) in
/-- **The rounds of the algorithm computing the completion**: at bound `0` the empty word; at bound
`j + 1` the empty word and the one-letter right extensions of the prefixes retained at bound `j`, in
order. -/
def retainRounds : ℕ → List (List A)
  | 0 => retainScan test [] [[]]
  | j + 1 => retainScan test [] (roundCands letters r (retainRounds j))

variable {test letters}

omit [IsTrans (List A) r] in
/-- **The rounds compute the rule on the words of length at most `j`.** -/
theorem retainRounds_spec [IsStrictTotalOrder (List A) r] (hl : ∀ ℓ, ℓ ∈ letters)
    (htest : ∀ acc p, (∀ q ∈ acc, r q p) →
      (test acc p = true ↔ RowIndep ρ δ f V {q | q ∈ acc} p))
    (hwf : WellFounded fun q p => (fun s => f (q ++ s)) ≠ 0 ∧ r q p)
    (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) (hρ : ∀ u v, ρ (u ++ v) = ρ u + ρ v)
    (hmono : ∀ u v, r u v → ρ u ≤ ρ v) (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V) (j : ℕ) :
    RetainSpec ρ r δ f V {p | p.length ≤ j} {p | p ∈ retainRounds r test letters j} ∧
      (retainRounds r test letters j).Pairwise r := by
  have : Finite A := Set.finite_univ_iff.1 ((List.finite_toSet letters).subset fun x _ => hl x)
  induction j with
  | zero =>
    obtain ⟨h1, h2⟩ := retainScan_spec htest (List.pairwise_singleton r [])
    refine ⟨?_, h2⟩
    have e : {p : List A | p.length ≤ 0} = {p | p ∈ [[]]} := by
      ext p; simp [List.length_eq_zero_iff]
    rw [e]
    exact h1
  | succ j ih =>
    set X := retainRounds r test letters j
    obtain ⟨h1, h2⟩ := retainScan_spec htest (pairwise_roundCands (letters := letters) X)
    refine ⟨?_, h2⟩
    obtain ⟨Y, hY, hYC⟩ := exists_retainSpec (ρ := ρ) (r := r) (δ := δ) (f := f) (V := V)
      (List.finite_length_le A (j + 1))
    have hYL : Y ⊆ {p | p ∈ roundCands letters r X} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, mem_roundCands]
      rcases List.eq_nil_or_concat p with h | ⟨q, ℓ, rfl⟩
      · exact Or.inl h
      · rw [List.concat_eq_append] at hp ⊢
        have hq : q.length ≤ j := by
          have := hYC hp; simp only [Set.mem_ofPred_eq, List.length_append] at this
          simp at this; omega
        refine Or.inr ⟨q, retainSpec_succ_subset hR hρ hmono hV ih.1 hY
          (fun q hq ℓ => by simp only [Set.mem_ofPred_eq, List.length_append] at hq ⊢; simp; omega)
          hq hp, ℓ, hl ℓ, rfl⟩
    have hLC : {p | p ∈ roundCands letters r X} ⊆ {p : List A | p.length ≤ j + 1} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, mem_roundCands] at hp ⊢
      rcases hp with rfl | ⟨q, hq, ℓ, -, rfl⟩
      · simp
      · have := ((ih.1 q).1 hq).1
        simp only [Set.mem_ofPred_eq] at this
        simp; omega
    have e := retainSpec_unique hwf h1 hY hYL hLC
    change RetainSpec ρ r δ f V {p | p.length ≤ j + 1}
      {p | p ∈ retainScan test [] (roundCands letters r X)}
    rw [e]
    exact hY

end Rounds

end Counting
