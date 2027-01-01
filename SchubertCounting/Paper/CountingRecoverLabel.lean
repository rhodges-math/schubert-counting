module

public import SchubertCounting.Paper.CountingRecoverFace
public import SchubertCounting.Paper.CountingMembershipCode

/-!
# Recovering the label from selected vertices

The verifier selects vertices of the face of `𝒬` minimizing `ka − χΩ`, preferring the positions
in position order (`Counting.rhoPos`), or the position `e` first and then the others in position
order (`Counting.rhoAt e`).
* **Completeness**: at
  the costs `a = W*` of a consistent label `L` the selections give `(k_0, 1_J)` and, for `e ∉ J`,
  `(k_0 + α_e, 1_{J − j(e) + e})`: maximizing the indicator in position order picks the first
  position of each class, and giving `e` priority changes only the choice in its class.
* **Soundness**: if the selections at some costs `a` have the form
  of a consistent label `L` (row sets `J` and `J − j(e) + e`, rows `α_e = k_e − k̂`), then
  `a = W*` for `L` and the first selected vertex is `(k_0, 1_J)`.
-/

@[expose] public section

namespace Counting

open Finset

variable {n : ℕ}

/-- The position order as a priority. -/
noncomputable def rhoPos (n : ℕ) (e : LowerPos n) : ℕ := (posIdx n e).val

/-- The priority with `e₀` first and the other positions in position order. -/
noncomputable def rhoAt (e₀ e : LowerPos n) : ℕ :=
  if e = e₀ then 0 else if e < e₀ then (posIdx n e).val + 1 else (posIdx n e).val

/-- The numbering of positions is strictly increasing. -/
theorem posIdx_lt_iff {e f : LowerPos n} : (posIdx n e).val < (posIdx n f).val ↔ e < f := by
  rw [← Fin.lt_def]; exact (posIdx n).lt_iff_lt

/-- The position order is a priority. -/
theorem isPriority_rhoPos : IsPriority (rhoPos n) :=
  ⟨fun _ _ h => (posIdx n).injective (Fin.ext h), fun e => (posIdx n e).isLt⟩

/-- `e₀` has priority `0`. -/
theorem rhoAt_self (e₀ : LowerPos n) : rhoAt e₀ e₀ = 0 := by simp [rhoAt]

/-- A position before `e₀` moves one place back. -/
theorem rhoAt_of_lt {e₀ e : LowerPos n} (h : e < e₀) : rhoAt e₀ e = (posIdx n e).val + 1 := by
  simp [rhoAt, h.ne, h]

/-- A position after `e₀` keeps its place. -/
theorem rhoAt_of_gt {e₀ e : LowerPos n} (h : e₀ < e) : rhoAt e₀ e = (posIdx n e).val := by
  simp [rhoAt, h.ne', not_lt.2 h.le]

/-- The position order with `e₀` first is a priority. -/
theorem isPriority_rhoAt (e₀ : LowerPos n) : IsPriority (rhoAt e₀) := by
  have hlt : ∀ e, (posIdx n e).val < numLower n := fun e => (posIdx n e).isLt
  have hval : ∀ e, rhoAt e₀ e = 0 ∧ e = e₀ ∨ rhoAt e₀ e = (posIdx n e).val + 1 ∧ e < e₀ ∨
      rhoAt e₀ e = (posIdx n e).val ∧ e₀ < e := fun e => by
    rcases lt_trichotomy e e₀ with h | h | h
    · exact Or.inr (Or.inl ⟨rhoAt_of_lt h, h⟩)
    · exact Or.inl ⟨h ▸ rhoAt_self e₀, h⟩
    · exact Or.inr (Or.inr ⟨rhoAt_of_gt h, h⟩)
  refine ⟨fun f g h => ?_, fun e => ?_⟩
  · rcases hval f with ⟨hf, hf'⟩ | ⟨hf, hf'⟩ | ⟨hf, hf'⟩ <;>
      rcases hval g with ⟨hg, hg'⟩ | ⟨hg, hg'⟩ | ⟨hg, hg'⟩ <;> rw [hf, hg] at h
    · rw [hf', hg']
    · omega
    · have := posIdx_lt_iff.2 (hf' ▸ hg'); omega
    · omega
    · exact (posIdx n).injective (Fin.ext (by omega))
    · have h1 := posIdx_lt_iff.2 hf'; have h2 := posIdx_lt_iff.2 hg'; omega
    · have := posIdx_lt_iff.2 (hg' ▸ hf'); omega
    · have h1 := posIdx_lt_iff.2 hf'; have h2 := posIdx_lt_iff.2 hg'; omega
    · exact (posIdx n).injective (Fin.ext h)
  · rcases hval e with ⟨he, -⟩ | ⟨he, he'⟩ | ⟨he, -⟩ <;> rw [he]
    · exact lt_of_le_of_lt (Nat.zero_le _) (hlt e)
    · have := posIdx_lt_iff.2 he'; have := hlt e₀; omega
    · exact hlt e

/-- `e₀` comes first. -/
theorem rhoAt_self_lt {e₀ f : LowerPos n} (hf : f ≠ e₀) : rhoAt e₀ e₀ < rhoAt e₀ f := by
  rw [rhoAt_self]
  rcases lt_or_gt_of_ne hf with h | h
  · rw [rhoAt_of_lt h]; omega
  · rw [rhoAt_of_gt h]; have := posIdx_lt_iff.2 h; omega

/-- Other positions keep their order. -/
theorem rhoAt_lt {e₀ f g : LowerPos n} (hf : f ≠ e₀) (hg : g ≠ e₀) (h : f < g) :
    rhoAt e₀ f < rhoAt e₀ g := by
  have hfg := posIdx_lt_iff.2 h
  rcases lt_or_gt_of_ne hf with h1 | h1 <;> rcases lt_or_gt_of_ne hg with h2 | h2
  · rw [rhoAt_of_lt h1, rhoAt_of_lt h2]; omega
  · rw [rhoAt_of_lt h1, rhoAt_of_gt h2]
    have := posIdx_lt_iff.2 h1; have := posIdx_lt_iff.2 h2; omega
  · exact absurd (h.trans h2) (not_lt.2 h1.le)
  · rw [rhoAt_of_gt h1, rhoAt_of_gt h2]; exact hfg

variable {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- Every position of a transversal outside `I` is preceded, in the priority `ρ`, by a position
of `I` outside the transversal. -/
def Preceded (L : Label n (numParams a a' z)) (ρ : LowerPos n → ℕ) (I : Finset (LowerPos n)) :
    Prop :=
  ∀ s, IsTransversal L s → ∀ f ∈ s, f ∉ I → ∃ g ∈ I, g ∉ s ∧ ρ g < ρ f

/-- A transversal has one position in each class. -/
theorem transversal_eq (hL : L.IsLabel z) {s : Finset (LowerPos n)} (hT : IsTransversal L s)
    {f g : LowerPos n} (hf : f ∈ s) (hg : g ∈ s) (h : L.anchor f = L.anchor g) : f = g := by
  obtain ⟨e, -, he⟩ := hT (L.anchor g) (hL.anchor_anchor g)
  exact (he f ⟨hf, h⟩).trans (he g ⟨hg, rfl⟩).symm

/-- **The first difference.** If `ρ` is injective and `I` precedes, every transversal `s ≠ I`
omits a position `f₀ ∈ I` at which `s` and `I` first differ in the priority. -/
theorem exists_first {ρ : LowerPos n → ℕ} {I s : Finset (LowerPos n)} (hP : Preceded L ρ I)
    (hT : IsTransversal L s) (hne : s ≠ I) :
    ∃ f₀ ∈ I, f₀ ∉ s ∧ ∀ e, ρ e < ρ f₀ → (e ∈ I ↔ e ∈ s) := by
  classical
  have hD : ((I \ s) ∪ (s \ I)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at h
    exact hne (subset_antisymm h.2 h.1)
  obtain ⟨f₀, hf₀, hmin⟩ := ((I \ s) ∪ (s \ I)).exists_min_image ρ hD
  have hI : f₀ ∈ I \ s := by
    rcases mem_union.1 hf₀ with h | h
    · exact h
    · obtain ⟨g, hg, hgs, hlt⟩ := hP s hT f₀ (mem_sdiff.1 h).1 (mem_sdiff.1 h).2
      exact absurd (hmin g (mem_union_left _ (mem_sdiff.2 ⟨hg, hgs⟩))) (not_le.2 hlt)
  refine ⟨f₀, (mem_sdiff.1 hI).1, (mem_sdiff.1 hI).2, fun e he => ?_⟩
  by_contra h
  have : e ∈ (I \ s) ∪ (s \ I) := by
    by_cases heI : e ∈ I
    · exact mem_union_left _ (mem_sdiff.2 ⟨heI, fun hs => h (iff_of_true heI hs)⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨by tauto, heI⟩)
  exact absurd (hmin e this) (not_le.2 he)

variable (hL : L.IsLabel z)
include hL

/-- In position order the anchors precede. -/
theorem preceded_anchors : Preceded L (rhoPos n) (univ.image (anchorRows z L)) := by
  intro s hT f hf hfJ
  have hnf : L.anchor f ≠ f := fun h => hfJ ((mem_anchors_iff hL).2 h)
  refine ⟨L.anchor f, (mem_anchors_iff hL).2 (hL.anchor_anchor f), fun hs => hnf
    (transversal_eq hL hT hs hf (hL.anchor_anchor f)), ?_⟩
  exact posIdx_lt_iff.2 (lt_of_le_of_ne (hL.anchor_le f) hnf)

/-- With `e` first, the replacement `J − j(e) + e` precedes. -/
theorem preceded_replace {e : LowerPos n} (he : L.anchor e ≠ e) :
    Preceded L (rhoAt e) (replaceSet z L e) := by
  intro s hT f hf hfI
  have hfe : f ≠ e := fun h => hfI (h ▸ mem_insert_self _ _)
  have heI : e ∈ replaceSet z L e := mem_insert_self _ _
  by_cases hcl : L.anchor f = L.anchor e
  · refine ⟨e, heI, fun hes => hfe (transversal_eq hL hT hf hes hcl), rhoAt_self_lt hfe⟩
  · have hj : L.anchor f ∈ replaceSet z L e :=
      mem_insert_of_mem (mem_erase.2 ⟨hcl, (mem_anchors_iff hL).2 (hL.anchor_anchor f)⟩)
    have hfa : L.anchor f ≠ f := fun h => hfI (h ▸ hj)
    have hje : L.anchor f ≠ e := fun h => he (by rw [← h, hL.anchor_anchor])
    refine ⟨L.anchor f, hj, fun hs => hfa (transversal_eq hL hT hs hf (hL.anchor_anchor f)),
      rhoAt_lt hje hfe (lt_of_le_of_ne (hL.anchor_le f) hfa)⟩

end Counting
