module

public import SchubertCounting.SkewFields.CanonicalEchelon
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # First independent members of a list

For a list `x₀, x₁, …` and vectors `g xⱼ` in a vector space over a field `K`, the *first
independent* members are those `xⱼ` with `g xⱼ` outside the span of the earlier vectors (and of
a given subspace `V`). This is the selection used throughout the algorithms on linear
representations: the canonical words are the first independent derivatives in the order `≺`.

`SkewFields.firstIndep g V xs` is this selection (a specification), with
`SkewFields.sup_span_firstIndep` (the selected vectors span what the list spans) and, for a list
sorted by a strict order, `SkewFields.mem_firstIndep_iff` (membership tested against all earlier
members). `SkewFields.greedy` computes it by Gaussian elimination over a field with explicit
operations (`SkewFields.greedy_eq_firstIndep`), and `SkewFields.coords` computes coordinates in
a spanning family (`SkewFields.sum_coords_smul`).

Cost: `greedy` on `N` vectors of length `m` with an echelon list of at most `m` entries uses at
most `N · m · (2m + 1)` field operations and `N` inversions.
-/

@[expose] public section

namespace SkewFields

open Echelon

section Spec

variable {K W α : Type*} [Field K] [AddCommGroup W] [Module K W] (g : α → W)

open Classical in
/-- The members of a list whose vectors lie outside the span of `V` and of the earlier vectors. -/
noncomputable def firstIndep : Submodule K W → List α → List α
  | _, [] => []
  | V, x :: xs => if g x ∈ V then firstIndep V xs else x :: firstIndep (V ⊔ K ∙ g x) xs

/-- The members of `x :: xs` are `x` and the members of `xs`. -/
theorem setOf_mem_cons (x : α) (xs : List α) :
    {y | y ∈ x :: xs} = insert x {y | y ∈ xs} := by
  ext; simp

/-- The first independent members form a sublist. -/
theorem firstIndep_sublist (V : Submodule K W) (xs : List α) : (firstIndep g V xs).Sublist xs := by
  induction xs generalizing V with
  | nil => simp [firstIndep]
  | cons x xs ih =>
    rw [firstIndep]
    split_ifs
    · exact (ih V).cons x
    · exact (ih _).cons_cons x

/-- The selected vectors span, together with `V`, what the whole list spans. -/
theorem sup_span_firstIndep (V : Submodule K W) (xs : List α) :
    V ⊔ Submodule.span K (g '' {x | x ∈ firstIndep g V xs}) =
      V ⊔ Submodule.span K (g '' {x | x ∈ xs}) := by
  induction xs generalizing V with
  | nil => simp [firstIndep]
  | cons x xs ih =>
    rw [firstIndep, setOf_mem_cons, Set.image_insert_eq, Submodule.span_insert]
    split_ifs with h
    · rw [ih, ← sup_assoc, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]
    · rw [setOf_mem_cons, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc, ih,
        sup_assoc]

/-- For a list sorted by a strict order, a member is selected exactly when its vector lies
outside the span of `V` and of the vectors of all smaller members. -/
theorem mem_firstIndep_iff {lt : α → α → Prop} (hasym : ∀ a b, lt a b → ¬ lt b a)
    (V : Submodule K W) {xs : List α} (hs : xs.Pairwise lt) (x : α) :
    x ∈ firstIndep g V xs ↔
      x ∈ xs ∧ g x ∉ V ⊔ Submodule.span K (g '' {y | y ∈ xs ∧ lt y x}) := by
  have hirr : ∀ a, ¬ lt a a := fun a h => hasym a a h h
  induction xs generalizing V with
  | nil => simp [firstIndep]
  | cons x₀ xs ih =>
    rw [List.pairwise_cons] at hs
    have hnot : x₀ ∉ xs := fun h => hirr x₀ (hs.1 x₀ h)
    by_cases hx : x = x₀
    · subst hx
      have hP : {y | y ∈ x :: xs ∧ lt y x} = ∅ := by
        ext y
        simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | hy) h
        · exact hirr _ h
        · exact hasym _ _ (hs.1 y hy) h
      rw [hP, Set.image_empty, Submodule.span_empty, sup_bot_eq, firstIndep]
      split_ifs with h
      · simp only [h, not_true_eq_false, and_false, iff_false]
        exact fun hm => hnot ((firstIndep_sublist g V xs).subset hm)
      · simp [h]
    · have hm : ∀ l : List α, x ∈ x₀ :: l ↔ x ∈ l := fun l => by simp [hx]
      have hP : x ∈ xs → {y | y ∈ x₀ :: xs ∧ lt y x} = insert x₀ {y | y ∈ xs ∧ lt y x} := by
        intro hxs
        ext y
        simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hy, h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, h⟩
        · rintro (rfl | ⟨hy, h⟩)
          · exact ⟨Or.inl rfl, hs.1 x hxs⟩
          · exact ⟨Or.inr hy, h⟩
      rw [firstIndep]
      split_ifs with h
      · refine (ih V hs.2).trans ?_
        rw [hm]
        refine and_congr_right fun hxs => ?_
        rw [hP hxs, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc,
          sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]
      · rw [hm]
        refine (ih _ hs.2).trans ?_
        rw [hm]
        refine and_congr_right fun hxs => ?_
        rw [hP hxs, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc]

end Spec

section Algorithm

variable {K α : Type*} [Field K] [DecidableEq K] {m : ℕ} {T : Type*} [AddCommGroup T]
  [Module K T]

/-- Gaussian elimination over a list: returns the final echelon list and the selected members. -/
def greedy (vec : α → (Fin m → K) × T) :
    List (Entry K m T) → List α → List (Entry K m T) × List α
  | E, [] => (E, [])
  | E, x :: xs =>
    match pivot? (reduce E (vec x)).1 with
    | none => greedy vec E xs
    | some p =>
      let r := greedy vec (E ++ [mkEntry p (reduce E (vec x))]) xs
      (r.1, x :: r.2)

/-- The elimination keeps an echelon list, computes the first independent members, and spans
the list. -/
theorem greedy_spec (vec : α → (Fin m → K) × T) (xs : List α) :
    ∀ E, IsEch E → IsEch (greedy vec E xs).1 ∧
      (greedy vec E xs).2 = firstIndep (fun x => (vec x).1) (spanE E) xs ∧
      spanE (greedy vec E xs).1 = spanE E ⊔ Submodule.span K ((fun x => (vec x).1) '' {x | x ∈ xs})
  := by
  induction xs with
  | nil => intro E hE; simp [greedy, firstIndep, hE]
  | cons x xs ih =>
    intro E hE
    rw [greedy]
    split
    next h =>
      have hz := (reduce_eq_zero_iff hE (vec x)).1 (pivot?_none h)
      obtain ⟨h1, h2, h3⟩ := ih E hE
      refine ⟨h1, ?_, ?_⟩
      · rw [h2]; simp [firstIndep, hz]
      · rw [h3, setOf_mem_cons, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc,
          sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem (R := K) _ _).2 hz)]
    next p h =>
      have hp := pivot?_some h
      have hnz : (vec x).1 ∉ spanE E := fun hm =>
        hp (by rw [(reduce_eq_zero_iff hE (vec x)).2 hm]; rfl)
      obtain ⟨h1, h2, h3⟩ := ih _ (isEch_snoc_mkEntry hE (vec x) hp)
      rw [spanE_snoc_mkEntry E (vec x) hp] at h2 h3
      refine ⟨h1, ?_, ?_⟩
      · simp only
        rw [h2]; simp [firstIndep, hnz]
      · rw [h3, setOf_mem_cons, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc]

/-- Greedy elimination from the empty echelon list selects the first independent members. -/
theorem greedy_eq_firstIndep (vec : α → (Fin m → K) × T) (xs : List α) :
    (greedy vec [] xs).2 = firstIndep (fun x => (vec x).1) (⊥ : Submodule K (Fin m → K)) xs := by
  simpa using (greedy_spec vec xs [] IsEch.nil).2.1

/-- The elimination keeps tags consistent when every input is consistent. -/
theorem tagged_greedy {L : T →ₗ[K] (Fin m → K)} (vec : α → (Fin m → K) × T)
    (hv : ∀ x, (vec x).1 = L (vec x).2) (xs : List α) :
    ∀ E, Tagged L E → Tagged L (greedy vec E xs).1 := by
  induction xs with
  | nil => intro E hE; simpa [greedy] using hE
  | cons x xs ih =>
    intro E hE
    rw [greedy]
    split
    · exact ih E hE
    next p h => exact ih _ (tagged_snoc_mkEntry hE (hv x) p)

variable {N : ℕ}

/-- The linear combination map of a family of vectors. -/
def combo (ys : Fin N → Fin m → K) : (Fin N → K) →ₗ[K] (Fin m → K) where
  toFun c := ∑ j, c j • ys j
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

/-- The echelon list of a family, each vector tagged by its unit coordinate vector. -/
def coordEch (ys : Fin N → Fin m → K) : List (Entry K m (Fin N → K)) :=
  (greedy (fun j => (ys j, Pi.single j (1 : K))) [] (List.finRange N)).1

/-- Coordinates of a vector in a spanning family. -/
def coords (ys : Fin N → Fin m → K) (x : Fin m → K) : Fin N → K :=
  -(reduce (coordEch ys) (x, 0)).2

/-- The coordinates of a vector of the span express it in the family. -/
theorem sum_coords_smul (ys : Fin N → Fin m → K) {x : Fin m → K}
    (hx : x ∈ Submodule.span K (Set.range ys)) : ∑ j, coords ys x j • ys j = x := by
  have hspec := greedy_spec (fun j => (ys j, Pi.single j (1 : K))) (List.finRange N) [] IsEch.nil
  have hT : Tagged (combo ys) (coordEch ys) := by
    refine tagged_greedy _ ?_ _ [] (by simp [Tagged])
    intro j
    simp [combo, Pi.single_apply, ite_smul, Finset.sum_ite_eq']
  have hsp : spanE (coordEch ys) = Submodule.span K (Set.range ys) := by
    show spanE (greedy _ [] _).1 = _
    rw [hspec.2.2, spanE_nil, bot_sup_eq]
    congr 1
    ext y; simp
  have := eq_L_neg_reduce hspec.1 hT (hsp ▸ hx)
  exact (this.trans rfl).symm

end Algorithm

end SkewFields
