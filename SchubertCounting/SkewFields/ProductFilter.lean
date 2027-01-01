module

public import SchubertCounting.SkewFields.ProductRep

/-! # The reduction filter and the cycles of a product representation

* `SkewFields.LinRep.filter R` remembers the last letter (or the empty start) and omits the
  transitions that would introduce an inverse pair (the reduction filter). It
  has dimension `r (1 + |𝒜|)` and represents `R` on reduced words and zero on unreduced ones
  (`SkewFields.LinRep.eval_filter`).
* Every closed walk of `cutRep` lies in one diagonal block, since the transitions are block upper
  triangular; so positive cycles of the factors give positive cycles of `cutRep`
  (`SkewFields.LinRep.positiveCycles_cutRep`), and positive cycles survive the filter
  (`SkewFields.LinRep.positiveCycles_filter`).
-/

@[expose] public section

namespace SkewFields

open Matrix FreeGroup

/-- A map of labelled graphs maps walks to walks. -/
theorem LWalk.map {V V' L : Type*} {E : V → L → V → Prop} {E' : V' → L → V' → Prop}
    (f : V → V') (hE : ∀ u ℓ v, E u ℓ v → E' (f u) ℓ (f v)) {u v : V} {s : List L}
    (h : LWalk E u s v) : LWalk E' (f u) s (f v) := by
  induction h with
  | nil v => exact .nil _
  | cons e _ ih => exact .cons (hE _ _ _ e) ih

namespace LinRep

variable {K ι σ : Type*} [Field K] [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- The reduction filter: states record the last letter, or `none` at the empty start. -/
def filter (R : LinRep K (ι × Bool) σ) : LinRep K (ι × Bool) (σ × Option (ι × Bool)) where
  start x := if x.2 = none then R.start x.1 else 0
  trans ℓ x y := if y.2 = some ℓ ∧ x.2 ≠ some (letterInv ℓ) then R.trans ℓ x.1 y.1 else 0
  term x := R.term x.1

variable (R : LinRep K (ι × Bool) σ)

omit [Fintype σ] [DecidableEq σ] in
/-- The transitions of the reduction filter: those of `R` into the state remembering `ℓ`, unless the
previous letter was `ℓ⁻¹`. -/
theorem filter_trans (ℓ : ι × Bool) (x y : σ × Option (ι × Bool)) : (filter R).trans ℓ x y =
    if y.2 = some ℓ ∧ x.2 ≠ some (letterInv ℓ) then R.trans ℓ x.1 y.1 else 0 := rfl

/-- The matrix of `w ℓ` is `M_w M_ℓ`. -/
theorem mat_append_singleton {L : Type*} (R : LinRep K L σ) (w : List L) (ℓ : L) :
    R.mat (w ++ [ℓ]) = R.mat w * R.trans ℓ := by
  rw [mat_append, mat_cons, mat_nil, mul_one]

variable [Fintype ι]

open Classical in
/-- The reached rows of the reduction filter: those of `R` at reduced words, in the state
remembering the last letter, and zero otherwise. -/
theorem vecMul_mat_filter (w : Word ι) (x : σ × Option (ι × Bool)) :
    ((filter R).start ᵥ* (filter R).mat w) x =
      if FreeGroup.IsReduced w ∧ x.2 = w.getLast? then (R.start ᵥ* R.mat w) x.1 else 0 := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    simp only [mat_nil, vecMul_one]
    simp [filter]
  | append_singleton w ℓ ih =>
    rw [mat_append_singleton, ← vecMul_vecMul, mat_append_singleton, ← vecMul_vecMul]
    have hlast : (w ++ [ℓ]).getLast? = some ℓ := by simp
    rw [hlast]
    rw [show ((filter R).start ᵥ* (filter R).mat w ᵥ* (filter R).trans ℓ) x =
        ∑ y, ((filter R).start ᵥ* (filter R).mat w) y * (filter R).trans ℓ y x from rfl,
      show (R.start ᵥ* R.mat w ᵥ* R.trans ℓ) x.1 =
        ∑ s, (R.start ᵥ* R.mat w) s * R.trans ℓ s x.1 from rfl]
    simp only [ih, filter_trans]
    rw [Fintype.sum_prod_type]
    dsimp only
    by_cases hc : FreeGroup.IsReduced w ∧ w.getLast? ≠ some (letterInv ℓ) ∧ x.2 = some ℓ
    · rw [ite_eq_left ⟨isReduced_append_singleton.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single w.getLast?]
      · rw [ite_eq_left ⟨hc.1, rfl⟩, ite_eq_left ⟨hc.2.2, hc.2.1⟩]
      · intro o _ ho
        rw [ite_eq_right (fun h => ho h.2), zero_mul]
      · simp
    · rw [ite_eq_right fun h => hc ⟨(isReduced_append_singleton.mp h.1).1,
        (isReduced_append_singleton.mp h.1).2, h.2⟩]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun o _ => ?_
      by_cases h1 : FreeGroup.IsReduced w ∧ o = w.getLast?
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => hc ⟨h1.1, h1.2 ▸ h2.2, h2.1⟩), mul_zero]
      · rw [ite_eq_right h1, zero_mul]

open Classical in
/-- The filter represents `R` on reduced words and zero on unreduced ones. -/
theorem eval_filter (w : Word ι) :
    (filter R).eval w = if FreeGroup.IsReduced w then R.eval w else 0 := by
  rw [eval, dotProduct_mulVec]
  simp only [dotProduct, vecMul_mat_filter]
  rw [Fintype.sum_prod_type]
  split_ifs with hw
  · rw [eval, dotProduct_mulVec]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single w.getLast?]
    · simp [hw, filter]
    · intro o _ ho; rw [ite_eq_right (fun h => ho h.2), zero_mul]
    · simp
  · exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun o _ => by simp [hw]

omit [DecidableEq σ] [DecidableEq ι] in
/-- The reduction filter has `r (1 + |𝒜|)` states. -/
theorem card_filter :
    Fintype.card (σ × Option (ι × Bool)) = Fintype.card σ * (1 + Fintype.card (ι × Bool)) := by
  rw [Fintype.card_prod, Fintype.card_option, add_comm]

section Cycles

variable {σ₁ σ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
  (R₁ : LinRep K (ι × Bool) σ₁) (R₂ : LinRep K (ι × Bool) σ₂) (C : Matrix σ₁ σ₂ K)

omit [DecidableEq ι] [Fintype ι] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂] in
/-- A walk of `cutRep` that starts in the second block stays there. -/
theorem walk_cutRep_inr {x y : σ₁ ⊕ σ₂} {s : Word ι}
    (h : LWalk (cutRep R₁ R₂ C).Edge x s y) (j : σ₂) (hx : x = Sum.inr j) :
    ∃ j', y = Sum.inr j' ∧ LWalk R₂.Edge j s j' := by
  induction h generalizing j with
  | nil v => exact ⟨j, hx, .nil j⟩
  | @cons u v w ℓ s e _ ih =>
    subst hx
    rcases v with i | j''
    · exact absurd (by simp [cutRep]) e
    · obtain ⟨j', hy, hw⟩ := ih j'' rfl
      have e' : R₂.trans ℓ j j'' ≠ 0 := by simpa [Edge, cutRep] using e
      exact ⟨j', hy, .cons e' hw⟩

omit [DecidableEq ι] [Fintype ι] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂] in
/-- A walk of `cutRep` between states of the first block stays in the first block. -/
theorem walk_cutRep_inl {x y : σ₁ ⊕ σ₂} {s : Word ι}
    (h : LWalk (cutRep R₁ R₂ C).Edge x s y) (i i' : σ₁) (hx : x = Sum.inl i)
    (hy : y = Sum.inl i') : LWalk R₁.Edge i s i' := by
  induction h generalizing i with
  | nil v =>
    rw [hx] at hy
    cases hy
    exact .nil _
  | @cons u v w ℓ s e hrest ih =>
    subst hx
    rcases v with i'' | j
    · have e' : R₁.trans ℓ i i'' ≠ 0 := by simpa [Edge, cutRep] using e
      exact .cons e' (ih i'' rfl hy)
    · obtain ⟨j', hy', -⟩ := walk_cutRep_inr R₁ R₂ C hrest j rfl
      rw [hy] at hy'
      cases hy'

variable [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ}

omit [DecidableEq ι] [Fintype ι] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂] in
/-- Positive cycles of the factors give positive cycles of `cutRep`. -/
theorem positiveCycles_cutRep (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) :
    (cutRep R₁ R₂ C).PositiveCycles a := by
  intro x w hw hc
  rcases x with i | j
  · exact h₁ i w hw (walk_cutRep_inl R₁ R₂ C hc i i rfl rfl)
  · obtain ⟨j', hj, hw'⟩ := walk_cutRep_inr R₁ R₂ C hc j rfl
    cases hj
    exact h₂ j w hw hw'

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- Positive cycles survive the reduction filter. -/
theorem positiveCycles_filter (h : R.PositiveCycles a) : (filter R).PositiveCycles a := by
  intro x w hw hc
  refine h x.1 w hw (hc.map Prod.fst fun u ℓ v e => ?_)
  change (filter R).trans ℓ u v ≠ 0 at e
  rw [filter_trans] at e
  by_cases hcond : v.2 = some ℓ ∧ u.2 ≠ some (letterInv ℓ)
  · rw [ite_eq_left hcond] at e; exact e
  · exact absurd (ite_eq_right hcond) e

end Cycles

end LinRep

end SkewFields
