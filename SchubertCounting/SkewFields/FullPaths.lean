module

public import SchubertCounting.SkewFields.BiOrder
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Vector

/-! # Well-ordered products with finite multiplicities

For the path argument on represented functions we use the following property of a family of objects
with products in an ordered group `G`: the products form a well-ordered set, and only finitely many
objects have any given product (`SkewFields.GoodOn`). It is preserved by finite unions, images,
pairs (`SkewFields.GoodOn.prod`), and lists of objects with products strictly greater than the
identity (`SkewFields.GoodOn.lists`).
-/

@[expose] public section

namespace SkewFields

open Set

variable {G : Type*} [LinearOrder G] {α β ι : Type*}

/-- The products `π x`, `x ∈ X`, form a well-ordered set, and each product is attained by only
finitely many `x ∈ X`. -/
def GoodOn (X : Set α) (π : α → G) : Prop :=
  (π '' X).IsPWO ∧ ∀ g, {x | x ∈ X ∧ π x = g}.Finite

/-- Finitely many objects have well-ordered products with finite multiplicities. -/
theorem GoodOn.of_finite {X : Set α} (π : α → G) (hX : X.Finite) : GoodOn X π :=
  ⟨(hX.image π).isPWO, fun _ => hX.subset fun _ hx => hx.1⟩

/-- Images: a family covered by a good family with the same products is good. -/
theorem GoodOn.of_image {X : Set α} {π : α → G} {Y : Set β} {σ : β → G} (f : α → β)
    (h : GoodOn X π) (hY : Y ⊆ f '' X) (hσ : ∀ x ∈ X, σ (f x) = π x) : GoodOn Y σ := by
  refine ⟨h.1.mono ?_, fun g => ((h.2 g).image f).subset ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hY hy
    exact ⟨x, hx, (hσ x hx).symm⟩
  · rintro y ⟨hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hY hy
    exact ⟨x, ⟨hx, (hσ x hx).symm⟩, rfl⟩

/-- The property `GoodOn` passes to subsets. -/
theorem GoodOn.subset {X Y : Set α} {π : α → G} (h : GoodOn X π) (hY : Y ⊆ X) : GoodOn Y π :=
  h.of_image id (by simpa using hY) fun _ _ => rfl

/-- The property `GoodOn` is preserved by unions of two sets. -/
theorem GoodOn.union {X Y : Set α} {π : α → G} (h₁ : GoodOn X π) (h₂ : GoodOn Y π) :
    GoodOn (X ∪ Y) π := by
  refine ⟨by rw [image_union]; exact h₁.1.union h₂.1, fun g => ((h₁.2 g).union (h₂.2 g)).subset ?_⟩
  rintro x ⟨hx | hx, rfl⟩
  · exact Or.inl ⟨hx, rfl⟩
  · exact Or.inr ⟨hx, rfl⟩

/-- The property `GoodOn` is preserved by finite unions. -/
theorem GoodOn.biUnion {X : ι → Set α} {π : α → G} (T : Finset ι) (h : ∀ i ∈ T, GoodOn (X i) π) :
    GoodOn (⋃ i ∈ T, X i) π := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using GoodOn.of_finite π finite_empty
  | insert i T _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [LinearOrder G] in
/-- If each product is attained by finitely many objects, each list of products is attained by
finitely many lists of objects. -/
theorem finite_lists_map_eq {X : Set α} {π : α → G} (h : ∀ g, {x | x ∈ X ∧ π x = g}.Finite)
    (q : List G) : {l : List α | (∀ x ∈ l, x ∈ X) ∧ l.map π = q}.Finite := by
  induction q with
  | nil => exact (finite_singleton []).subset fun l hl => by simpa using hl.2
  | cons g q ih =>
    refine (((h g).prod ih).image fun z => z.1 :: z.2).subset ?_
    rintro (_ | ⟨x, l⟩) ⟨hl, he⟩
    · simp at he
    · simp only [List.map_cons, List.cons.injEq] at he
      exact ⟨(x, l), ⟨⟨hl x (by simp), he.1⟩, fun y hy => hl y (by simp [hy]), he.2⟩, rfl⟩

variable [Group G] [MulLeftMono G] [MulRightMono G]

/-- Pairs: the products `π x * σ y`. -/
theorem GoodOn.prod {X : Set α} {π : α → G} {Y : Set β} {σ : β → G} (h₁ : GoodOn X π)
    (h₂ : GoodOn Y σ) : GoodOn (X ×ˢ Y) fun z => π z.1 * σ z.2 := by
  refine ⟨(isPWO_mul h₁.1 h₂.1).mono ?_, fun g => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z.1, ⟨z.1, hz.1, rfl⟩, σ z.2, ⟨z.2, hz.2, rfl⟩, rfl⟩
  · refine ((finite_factorizations h₁.1 h₂.1 g).biUnion fun a _ =>
      (h₁.2 a).prod (h₂.2 (a⁻¹ * g))).subset ?_
    rintro z ⟨hz, rfl⟩
    have e : σ z.2 = (π z.1)⁻¹ * (π z.1 * σ z.2) := (inv_mul_cancel_left _ _).symm
    exact mem_biUnion (x := π z.1) ⟨⟨z.1, hz.1, rfl⟩, ⟨z.2, hz.2, e⟩⟩
      ⟨⟨hz.1, rfl⟩, hz.2, e⟩

/-- Only finitely many lists from a well-ordered set strictly above the identity have a given
product. -/
theorem finite_lists_of_prod_eq {s : Set G} (hs : s.IsPWO) (h1 : ∀ x ∈ s, 1 < x) (a : G) :
    {l : List G | (∀ x ∈ l, x ∈ s) ∧ l.prod = a}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have hl := hs.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  obtain ⟨m, n, hmn, hle⟩ := hl (fun n => ⟨(e n : List G), (e n).2.1⟩)
  have hne : (e m : List G) ≠ e n := fun h => hmn.ne (e.injective (Subtype.ext h))
  have := prod_lt_prod_of_sublistForall₂ hle (fun x hx => h1 x ((e n).2.1 x hx)) hne
  rw [(e m).2.2, (e n).2.2] at this
  exact lt_irrefl _ this

/-- Lists of objects with products strictly above the identity. -/
theorem GoodOn.lists {X : Set α} {π : α → G} (h : GoodOn X π) (hpos : ∀ x ∈ X, 1 < π x) :
    GoodOn {l : List α | ∀ x ∈ l, x ∈ X} fun l => (l.map π).prod := by
  have hs : ∀ y ∈ π '' X, 1 < y := by rintro _ ⟨x, hx, rfl⟩; exact hpos x hx
  refine ⟨(isPWO_listProds h.1 fun y hy => (hs y hy).le).mono ?_, fun g => ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    exact mem_iUnion.2 ⟨_, l.map π, rfl, by
      simpa using fun x hx => ⟨x, hl x hx, rfl⟩, rfl⟩
  · refine ((finite_lists_of_prod_eq h.1 hs g).biUnion fun q _ =>
      finite_lists_map_eq h.2 q).subset ?_
    rintro l ⟨hl, rfl⟩
    refine mem_biUnion (x := l.map π) ⟨?_, rfl⟩ ⟨hl, rfl⟩
    simpa using fun x hx => ⟨x, hl x hx, rfl⟩

end SkewFields
