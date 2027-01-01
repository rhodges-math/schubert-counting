module

public import SchubertCounting.Paper.CountingCompletionPartial
public import SchubertCounting.Paper.CountingCompletionRule

/-!
# The canonical completion

Let `f ∈ 𝕜((F))` have a full canonical representation, `δ` a cutoff, and `b₁, …, b_m` an ordered
basis of an old space `V` closed under derivatives. The partial Hankel rank bound with `g = f` and
`r` the Hankel rank of `f` shows that the retained set is finite (`Counting.retainedAt_finite`). One
new state is used for each retained prefix, in increasing order `≺` (`Counting.retainedList`), and
the row of every other prefix `q` is expressed on `D_q` by the old basis and the earlier retained
rows (`Counting.canonCoef`, `Counting.isExpr_canonCoef`).

* `Counting.canonCompletion`: the canonical completion as a function on words, after the
  reduction filter (zero on unreduced words). It depends only on the prescribed data, the cutoff
  and the ordered old basis.
* `Counting.canonCompletion_eq`: it has the prescribed coefficients `f(w)` for `ρ(w) < δ`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- A finite set has an increasing enumeration for a strict total order. -/
theorem exists_sorted_list {α : Type*} {r : α → α → Prop} [IsStrictTotalOrder α r] {S : Set α}
    (hS : S.Finite) : ∃ l : List α, l.Pairwise r ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  classical
  let le : α → α → Prop := fun x y => x = y ∨ r x y
  have : IsTrans α le := ⟨fun x y z hxy hyz => by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (_root_.trans hxy hyz)⟩
  have : Std.Antisymm le := ⟨fun x y hxy hyx => by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact absurd (_root_.trans hxy hyx) (irrefl x)⟩
  have : Std.Total le := ⟨fun x y => by
    rcases trichotomous_of r x y with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)⟩
  refine ⟨hS.toFinset.sort le, ?_, fun x => by simp [Finset.mem_sort]⟩
  exact ((Finset.pairwise_sort _ le).and (Finset.sort_nodup _ le)).imp
    fun h => h.1.resolve_left h.2

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] {k : Type*} [Field k]
variable (a : ι → ℤ) (δ : ℤ) (f : SeriesField k ι a) {n : ℕ} {p : Fin n → Word ι}
  {α β : Fin n → k} {M : ι × Bool → Matrix (Fin n) (Fin n) k}
  {m : ℕ} (b : Fin m → Word ι → k)

omit [Fintype ι] in
/-- The Hankel rank of a function with a full canonical representation of dimension `n` is at
most `n`, also over `K₀ = 𝕜((z))` after embedding the coefficients as constants. -/
theorem rank_derivSpan_const_le
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β) :
    Module.rank (Laurent k) (derivSpan fun w =>
      (MNSeries.C ((CentralCoeffs.free k a).wordCoeff f w) : Laurent k)) ≤ n := by
  have := hankelRank_le_of_derivs (fun w =>
      (MNSeries.C ((CentralCoeffs.free k a).wordCoeff f w) : Laurent k))
    (fun i s => MNSeries.C ((CentralCoeffs.free k a).wordCoeff f (p i ++ s))) fun q => by
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun i => MNSeries.C ((α ᵥ* (q.map M).prod) i), ?_⟩
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wordDeriv_apply, hf.deriv_eq q s,
      map_sum, map_mul]
  rw [Fintype.card_fin] at this
  exact this

variable (V : Submodule k (Word ι → k)) in
/-- **The retained set is finite** (the partial Hankel rank bound with `g = f`). -/
theorem retainedAt_finite
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hV : ∀ v ∈ V, ∀ ℓ, (fun s => v (ℓ :: s)) ∈ V) :
    {q | retainedAt a δ f hf V q}.Finite := by
  refine (partialRank a δ f hf V hV (K := k)
    (fun w => MNSeries.C ((CentralCoeffs.free k a).wordCoeff f w)) n
    ((rank_map_le _ _).trans (rank_derivSpan_const_le a f hf)) fun w j _ => ?_).2.2.1
  simp [coeffL_zero]

/-- The retained prefixes in increasing order `≺`, for the old space spanned by `b`. -/
noncomputable def retainedList
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hV : ∀ v ∈ Submodule.span k (Set.range b), ∀ ℓ, (fun s => v (ℓ :: s)) ∈
      Submodule.span k (Set.range b)) : List (Word ι) :=
  (exists_sorted_list (r := wordPrec a) (retainedAt_finite a δ f _ hf hV)).choose

open Classical in
/-- The canonical expressions: for a prefix that is not retained, the unique expression of its
row on `D_q` by the old basis and the earlier retained rows (zero if there is none). -/
noncomputable def canonCoef (ps : List (Word ι)) (q : Word ι) : Fin m ⊕ Word ι →₀ k :=
  if h : ∃ c, IsExpr (wordRho a) (wordPrec a) δ ((CentralCoeffs.free k a).wordCoeff f) b ps q c
  then h.choose else 0

open Classical in
/-- **The canonical completion** of the coefficients of `f` below `δ` with the ordered old basis
`b`: one new state for each retained prefix, transitions by the canonical expressions,
old functions applied to the remaining suffix, followed by the reduction filter. -/
noncomputable def canonCompletion
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hV : ∀ v ∈ Submodule.span k (Set.range b), ∀ ℓ, (fun s => v (ℓ :: s)) ∈
      Submodule.span k (Set.range b)) (w : Word ι) : k :=
  if FreeGroup.IsReduced w then
    completionVal (wordRho a) δ ((CentralCoeffs.free k a).wordCoeff f) b
      (retainedAt a δ f hf (Submodule.span k (Set.range b)))
      (canonCoef a δ f b (retainedList a δ f b hf hV)) w
  else 0

/-- The canonical expressions are expressions for every prefix that is not retained. -/
theorem isExpr_canonCoef
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hV : ∀ v ∈ Submodule.span k (Set.range b), ∀ ℓ, (fun s => v (ℓ :: s)) ∈
      Submodule.span k (Set.range b)) (q : Word ι)
    (hq : ¬ retainedAt a δ f hf (Submodule.span k (Set.range b)) q) :
    IsExpr (wordRho a) (wordPrec a) δ ((CentralCoeffs.free k a).wordCoeff f) b
      (retainedList a δ f b hf hV) q (canonCoef a δ f b (retainedList a δ f b hf hV) q) := by
  have hps := (exists_sorted_list (r := wordPrec a)
    (retainedAt_finite a δ f _ hf hV)).choose_spec.2
  have hex : ∃ c, IsExpr (wordRho a) (wordPrec a) δ ((CentralCoeffs.free k a).wordCoeff f) b
      (retainedList a δ f b hf hV) q c := by
    refine exists_expr ?_
    change ¬ IsRetained (wordRho a) (wordPrec a) δ ((CentralCoeffs.free k a).wordCoeff f)
      (Submodule.span k (Set.range b)) (hwf_of_isFullCanon f hf) q at hq
    rw [isRetained_iff, not_not] at hq
    have e : {q' | wordPrec a q' q ∧ IsRetained (wordRho a) (wordPrec a) δ
        ((CentralCoeffs.free k a).wordCoeff f) (Submodule.span k (Set.range b))
        (hwf_of_isFullCanon f hf) q'} =
        {p' | p' ∈ retainedList a δ f b hf hV ∧ wordPrec a p' q} := by
      ext q'
      exact ⟨fun h => ⟨(hps q').2 h.2, h.1⟩, fun h => ⟨h.2, (hps q').1 h.1⟩⟩
    rw [e] at hq
    exact hq
  rw [canonCoef, dite_eq_left hex]
  exact hex.choose_spec

/-- **The canonical completion has the prescribed coefficients**: `f(w)` for `ρ(w) < δ`. -/
theorem canonCompletion_eq
    (hf : IsFullCanon ((CentralCoeffs.free k a).wordCoeff f) (wordPrec a) p α M β)
    (hV : ∀ v ∈ Submodule.span k (Set.range b), ∀ ℓ, (fun s => v (ℓ :: s)) ∈
      Submodule.span k (Set.range b)) {w : Word ι} (hw : wordRho a w < δ) :
    canonCompletion a δ f b hf hV w = (CentralCoeffs.free k a).wordCoeff f w := by
  classical
  rw [canonCompletion]
  split_ifs with hred
  · have hps := (exists_sorted_list (r := wordPrec a)
      (retainedAt_finite a δ f _ hf hV)).choose_spec.2
    exact completionVal_eq (wordRho_append a) (fun _ _ h => wordRho_le_of_wordPrec a h)
      (isExpr_canonCoef a δ f b hf hV) (fun p' hp' => (hps p').1 hp') hw
  · exact (CentralCoeffs.wordCoeff_of_not_isReduced _ hred).symm

end Counting
