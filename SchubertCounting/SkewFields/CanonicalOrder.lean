module

public import SchubertCounting.SkewFields.FullPathsRep
public import SchubertCounting.SkewFields.CostOrder
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # The order `≺` on words

Words over letters `A` are compared by `SkewFields.wordLt φ lt`: first by their products in an
ordered group `G` (each letter `ℓ` giving `φ ℓ`), then the longer word first, then by dictionary
order for an order `lt` on letters. For the free group at costs `a`
(`SkewFields.CostGroup ι a`, letters `SkewFields.freeLetter a`) this is the order `≺` on
words in the free group.

* It is a strict total order (`SkewFields.wordLt.isStrictTotalOrder`), preserved by common right
  and left extension (`SkewFields.wordLt_append_right`).
* A nonempty word of product at most the identity makes every extension earlier
  (`SkewFields.wordLt_append_of_prod_le_one`); this rules out closed walks of product one.
* On words with distinct products the order is the group order (`SkewFields.wordProd_lt_of_wordLt`);
  reduced words have distinct products in the free group (`SkewFields.wordProd_freeLetter_inj`).
-/

@[expose] public section

namespace SkewFields

variable {A G : Type*} [Group G]

/-- The product of a concatenation is the product of the products. -/
theorem wordProd_append {φ : A → G} (u v : List A) :
    wordProd φ (u ++ v) = wordProd φ u * wordProd φ v := by
  simp [wordProd]

variable [LinearOrder G]

/-- The order `≺` on words: by product in `G`, then the longer word first, then dictionary order
for `lt` on letters. -/
def wordLt (φ : A → G) (lt : A → A → Prop) (u v : List A) : Prop :=
  wordProd φ u < wordProd φ v ∨ wordProd φ u = wordProd φ v ∧
    (v.length < u.length ∨ u.length = v.length ∧ List.Lex lt u v)

variable {φ : A → G} {lt : A → A → Prop}

/-- Dictionary order between words of equal length is preserved by common right extension. -/
theorem lex_append_right_of_length_eq {u v : List A} (h : List.Lex lt u v)
    (hl : u.length = v.length) (w : List A) : List.Lex lt (u ++ w) (v ++ w) := by
  induction h with
  | nil => simp at hl
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hl))

/-- The order `≺` on words is a strict total order. -/
instance wordLt.isStrictTotalOrder [IsStrictTotalOrder A lt] :
    IsStrictTotalOrder (List A) (wordLt φ lt) where
  trichotomous u v h₁ h₂ := by
    simp only [wordLt, not_or, not_and] at h₁ h₂
    have e₁ : wordProd φ u = wordProd φ v := le_antisymm (not_lt.1 h₂.1) (not_lt.1 h₁.1)
    have e₂ : u.length = v.length :=
      le_antisymm (not_lt.1 (h₁.2 e₁).1) (not_lt.1 (h₂.2 e₁.symm).1)
    exact Std.Trichotomous.trichotomous (r := List.Lex lt) u v ((h₁.2 e₁).2 e₂)
      ((h₂.2 e₁.symm).2 e₂.symm)
  irrefl u h := by
    have : IsStrictWeakOrder (List A) (List.Lex lt) := isStrictWeakOrder_of_isOrderConnected
    rcases h with h | ⟨-, h | ⟨-, h⟩⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
    · exact irrefl u h
  trans u v w h₁ h₂ := by
    have : IsStrictWeakOrder (List A) (List.Lex lt) := isStrictWeakOrder_of_isOrderConnected
    rcases h₁ with h₁ | ⟨e₁, h₁ | ⟨l₁, h₁⟩⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂ | ⟨l₂, h₂⟩⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₁ ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, Or.inl (h₂.trans h₁)⟩
    · exact Or.inr ⟨e₁.trans e₂, Or.inl (l₂ ▸ h₁)⟩
    · exact Or.inl (e₁ ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, Or.inl (l₁ ▸ h₂)⟩
    · exact Or.inr ⟨e₁.trans e₂, Or.inr ⟨l₁.trans l₂, _root_.trans h₁ h₂⟩⟩

/-- `≺` is preserved by common right extension. -/
theorem wordLt_append_right [MulRightMono G] {u v : List A} (h : wordLt φ lt u v) (w : List A) :
    wordLt φ lt (u ++ w) (v ++ w) := by
  simp only [wordLt, wordProd_append, List.length_append]
  rcases h with h | ⟨e, h | ⟨l, h⟩⟩
  · exact Or.inl (mul_lt_mul_left h _)
  · exact Or.inr ⟨by rw [e], Or.inl (by omega)⟩
  · exact Or.inr ⟨by rw [e], Or.inr ⟨by omega, lex_append_right_of_length_eq h l w⟩⟩

/-- A nonempty word of product at most the identity makes every extension earlier: the longer
word comes first. -/
theorem wordLt_append_of_prod_le_one [MulLeftMono G] (u : List A) {w : List A} (hw : w ≠ [])
    (h : wordProd φ w ≤ 1) : wordLt φ lt (u ++ w) u := by
  rw [wordLt, wordProd_append]
  rcases h.lt_or_eq with h | h
  · exact Or.inl (by simpa using mul_lt_mul_right h (wordProd φ u))
  · refine Or.inr ⟨by rw [h, mul_one], Or.inl ?_⟩
    rw [List.length_append]
    have := List.length_pos_iff.2 hw
    omega

/-- `≺` refines the group order. -/
theorem wordProd_le_of_wordLt {u v : List A} (h : wordLt φ lt u v) : wordProd φ u ≤ wordProd φ v :=
  h.elim le_of_lt fun h => h.1.le

/-- On words with distinct products `≺` is the group order. -/
theorem wordProd_lt_of_wordLt {u v : List A} (h : wordLt φ lt u v)
    (hinj : wordProd φ u = wordProd φ v → u = v) [IsStrictTotalOrder A lt] :
    wordProd φ u < wordProd φ v := by
  refine (wordProd_le_of_wordLt h).lt_of_ne fun e => ?_
  cases hinj e
  exact irrefl (r := wordLt φ lt) u h

section Free

variable {ι : Type*} (a : ι → ℤ)

/-- The letters `U_i = (i, true)` and `U_i⁻¹ = (i, false)` in the ordered free group. -/
def freeLetter (ℓ : ι × Bool) : CostGroup ι a := CostGroup.ofFreeGroup a (FreeGroup.mk [ℓ])

/-- The product of a word in the letters `U_i^{±1}` is the corresponding element of the free group.
-/
theorem wordProd_freeLetter (w : List (ι × Bool)) :
    wordProd (freeLetter a) w = CostGroup.ofFreeGroup a (FreeGroup.mk w) := by
  induction w with
  | nil => simp [wordProd]; rfl
  | cons ℓ w ih =>
    rw [wordProd, List.map_cons, List.prod_cons, ← wordProd, ih, freeLetter, ← map_mul,
      FreeGroup.mul_mk]
    rfl

/-- Reduced words have distinct products. -/
theorem wordProd_freeLetter_inj [DecidableEq ι] {u v : List (ι × Bool)} (hu : FreeGroup.IsReduced u)
    (hv : FreeGroup.IsReduced v) (h : wordProd (freeLetter a) u = wordProd (freeLetter a) v) :
    u = v := by
  rw [wordProd_freeLetter, wordProd_freeLetter] at h
  have := FreeGroup.reduce.sound ((CostGroup.ofFreeGroup a).injective h)
  rwa [hu.reduce_eq, hv.reduce_eq] at this

end Free

end SkewFields
