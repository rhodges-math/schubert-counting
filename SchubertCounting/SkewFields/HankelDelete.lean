module

public import SchubertCounting.SkewFields.WordsCoeff

/-! # Deletion of a final letter: linearity and supports

Facts about the deletion operator `J_ℓ` used for the Hankel rank of the entries of an inverse.

* `J_ℓ` is additive and commutes with multiplication by series on the kernel, i.e. it is
  `K₀`-linear (`SkewFields.deleteLast_central_mul`).
* The correction terms of the deletion identity are supported over the empty word and `ℓ⁻¹`
  (`SkewFields.freeSupp_deleteLast_letter_mul`).
* If `t` is supported over the empty word and the single letters, then `J_ℓ t` is supported over
  the empty word (`SkewFields.freeSupp_deleteLast`).
-/

@[expose] public section

noncomputable section

namespace SkewFields

open Set Function Pointwise

variable {ι : Type*} [DecidableEq ι]

/-- The group elements of the empty word and of the single letters: `none ↦ 1`,
`some ℓ ↦ [ℓ]`. -/
def letterElt : Option (ι × Bool) → FreeGroup ι
  | none => 1
  | some ℓ => FreeGroup.mk [ℓ]

omit [DecidableEq ι] in
/-- The map from the empty word and the letters to the free group is injective. -/
theorem letterElt_injective : Injective (letterElt (ι := ι)) := by
  classical
  rintro (_ | ℓ) (_ | m) h
  · rfl
  · exact absurd h.symm (mk_singleton_ne_one m)
  · exact absurd h (mk_singleton_ne_one ℓ)
  · have := congrArg FreeGroup.toWord h
    simp only [letterElt, toWord_mk_singleton, List.cons.injEq, and_true] at this
    rw [this]

/-- The reduced word `[m, ℓ⁻¹]` ends in `ℓ⁻¹` unless `m = ℓ`. -/
theorem getLast_mk_pair {m ℓ : ι × Bool} (h : m ≠ ℓ) :
    (FreeGroup.mk [m, letterInv ℓ]).toWord.getLast? = some (letterInv ℓ) := by
  have hr : FreeGroup.IsReduced [m, letterInv ℓ] := by
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨fun h1 => ?_, FreeGroup.IsReduced.singleton⟩
    by_contra h2
    apply h
    refine Prod.ext h1 ?_
    simp only [letterInv] at h1 h2 ⊢
    revert h2
    cases m.2 <;> cases ℓ.2 <;> simp
  rw [FreeGroup.toWord_mk, hr.reduce_eq]
  rfl

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  {P : FreeProj ι G} {k : Type*} [Field k]

omit [MulLeftMono G] in
/-- `J_ℓ` is additive. -/
theorem deleteLast_add (ℓ : ι × Bool) (f g : MNSeries G k) :
    deleteLast P ℓ (f + g) = deleteLast P ℓ f + deleteLast P ℓ g := by
  ext x; simp only [coeff_deleteLast, MNSeries.coeff_add]; split_ifs <;> simp

/-- `J_ℓ` commutes with finite sums. -/
theorem deleteLast_sum {α : Type*} (s : Finset α) (ℓ : ι × Bool) (f : α → MNSeries G k) :
    deleteLast P ℓ (∑ x ∈ s, f x) = ∑ x ∈ s, deleteLast P ℓ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp [coeff_deleteLast]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, deleteLast_add, ih]

/-- `J_ℓ` commutes with multiplication by a series on the kernel. -/
theorem deleteLast_central_mul (ℓ : ι × Bool) {c : MNSeries G k} (hc : IsCentralSeries P c)
    (h : MNSeries G k) : deleteLast P ℓ (c * h) = c * deleteLast P ℓ h := by
  ext g
  rw [coeff_deleteLast, MNSeries.coeff_mul, MNSeries.coeff_mul]
  have hend : ∀ x, c.coeff x ≠ 0 →
      (EndsIn P (x⁻¹ * g) (letterInv ℓ) ↔ EndsIn P g (letterInv ℓ)) := fun x hx => by
    rw [EndsIn, EndsIn, map_mul, map_inv, show P.π x = 1 from hc x hx, inv_one, one_mul]
  by_cases hg : EndsIn P g (letterInv ℓ)
  · rw [ite_eq_left hg]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_cases hx : c.coeff x = 0
    · rw [hx, zero_mul]
    · rw [coeff_deleteLast, ite_eq_left ((hend x hx).mpr hg), mul_zero]
  · rw [ite_eq_right hg]
    refine finsum_congr fun x => ?_
    by_cases hx : c.coeff x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [coeff_deleteLast, ite_eq_right (fun h => hg ((hend x hx).mp h)), mul_assoc]

/-- The set `{ε} ∪ 𝒜` of the empty word and the single letters, as group elements. -/
def letterSet (ι : Type*) : Set (FreeGroup ι) := range letterElt

omit [DecidableEq ι] in
/-- The identity lies in `{ε} ∪ 𝒜`. -/
theorem one_mem_letterSet : (1 : FreeGroup ι) ∈ letterSet ι := ⟨none, rfl⟩

omit [DecidableEq ι] in
/-- Every single letter lies in `{ε} ∪ 𝒜`. -/
theorem mk_mem_letterSet (ℓ : ι × Bool) : FreeGroup.mk [ℓ] ∈ letterSet ι := ⟨some ℓ, rfl⟩

/-- The correction term of the deletion identity is supported over `{ε} ∪ 𝒜`. -/
theorem freeSupp_deleteLast_letter_mul (ℓ b : ι × Bool) (f : MNSeries G k) :
    FreeSupp P (letterSet ι) (deleteLast P ℓ (MNSeries.of (P.letter b) * f) -
      MNSeries.of (P.letter b) * deleteLast P ℓ f) := by
  rw [deleteLast_letter_mul]
  refine FreeSupp.sub ?_ ?_
  · split_ifs
    · exact (freeSupp_restrictFree 1 f).mono (by simpa using one_mem_letterSet)
    · exact freeSupp_zero _
  · split_ifs
    · have h := ((freeSupp_of (P := P) (k := k) (P.letter (letterInv ℓ))).mul
        (freeSupp_restrictFree (FreeGroup.mk [ℓ]) f)).mul
        (freeSupp_of (P := P) (k := k) (P.letter (letterInv ℓ)))
      refine h.mono ?_
      simp only [Set.singleton_mul_singleton, Set.singleton_subset_iff, FreeProj.letter, P.π_σ,
        mk_letterInv, inv_mul_cancel, one_mul]
      rw [← mk_letterInv]
      exact mk_mem_letterSet _
    · exact freeSupp_zero _

omit [MulLeftMono G] in
/-- If `t` is supported over `{ε} ∪ 𝒜`, then `J_ℓ t` is supported over the empty word. -/
theorem freeSupp_deleteLast {ℓ : ι × Bool} {t : MNSeries G k}
    (ht : FreeSupp P (letterSet ι) t) : FreeSupp P (letterSet ι) (deleteLast P ℓ t) := by
  intro g hg
  rw [coeff_deleteLast] at hg
  by_cases hend : EndsIn P g (letterInv ℓ)
  · exact absurd (ite_eq_left hend) hg
  rw [ite_eq_right hend] at hg
  obtain ⟨e, he⟩ := ht _ hg
  rw [map_mul, FreeProj.letter, P.π_σ] at he
  have hπ : P.π g = letterElt e * (FreeGroup.mk [ℓ])⁻¹ := by rw [he, mul_inv_cancel_right]
  rcases e with _ | m
  · exfalso
    apply hend
    rw [EndsIn, hπ, letterElt, one_mul, ← mk_letterInv, toWord_mk_singleton]
    rfl
  · by_cases hm : m = ℓ
    · rw [hπ, letterElt, hm, mul_inv_cancel]; exact one_mem_letterSet
    · exfalso
      apply hend
      rw [EndsIn, hπ, letterElt, ← mk_letterInv, FreeGroup.mul_mk]
      exact getLast_mk_pair hm

end SkewFields
