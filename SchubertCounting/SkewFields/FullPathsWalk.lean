module

public import SchubertCounting.SkewFields.FullPaths

/-! # Path products in a graph with positive cycles

A finite directed graph has edges `E` with source `src`, target `tgt` and labels `lab` in an
ordered group `G`. Suppose every nonempty closed walk has product strictly greater than the
identity. Then the products of the walks between two given vertices form a well-ordered set,
with only finitely many walks for each product (`SkewFields.goodOn_walks`).

The proof allows intermediate vertices one at a time
(`SkewFields.walkSet`). A walk through a newly allowed vertex `v` factors into a first arrival,
a list of nonempty first-return loops and a final departure (`SkewFields.walkSet_insert`).
-/

@[expose] public section

namespace SkewFields

open Set

variable {V E : Type*} (src tgt : E → V)

/-- `IsWalk src tgt i l j`: the edges `l` form a walk from `i` to `j`. -/
inductive IsWalk : V → List E → V → Prop
  | nil (i : V) : IsWalk i [] i
  | cons {e : E} {l : List E} {j : V} : IsWalk (tgt e) l j → IsWalk (src e) (e :: l) j

variable {src tgt}

/-- The empty walk goes from `i` to `j` exactly when `i = j`. -/
theorem isWalk_nil_iff {i j : V} : IsWalk src tgt i [] j ↔ i = j :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ IsWalk.nil i⟩

/-- A walk starting with the edge `e` is the edge `e` from `i` followed by a walk from its target.
-/
theorem isWalk_cons_iff {i j : V} {e : E} {l : List E} :
    IsWalk src tgt i (e :: l) j ↔ src e = i ∧ IsWalk src tgt (tgt e) l j :=
  ⟨fun h => by cases h with | cons h => exact ⟨rfl, h⟩, fun ⟨h₁, h₂⟩ => h₁ ▸ IsWalk.cons h₂⟩

variable (src tgt)

/-- The walks from `i` to `j` whose intermediate vertices lie in `S`. -/
def walkSet (S : Set V) (i j : V) : Set (List E) :=
  {l | IsWalk src tgt i l j ∧ ∀ x ∈ (l.map tgt).dropLast, x ∈ S}

variable {src tgt}

/-- The empty walk lies in `walkSet` exactly when `i = j`. -/
theorem nil_mem_walkSet {S : Set V} {i j : V} : [] ∈ walkSet src tgt S i j ↔ i = j := by
  simp [walkSet, isWalk_nil_iff]

/-- A walk starting with the edge `e` lies in `walkSet` exactly when its remainder does and the
target of `e` is an allowed intermediate vertex. -/
theorem cons_mem_walkSet {S : Set V} {i j : V} {e : E} {l : List E} :
    e :: l ∈ walkSet src tgt S i j ↔
      src e = i ∧ l ∈ walkSet src tgt S (tgt e) j ∧ (l ≠ [] → tgt e ∈ S) := by
  simp only [walkSet, mem_ofPred_eq, isWalk_cons_iff, List.map_cons]
  rcases eq_or_ne l [] with rfl | hl
  · simp
  · rw [List.dropLast_cons_of_ne_nil (by simpa using hl)]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h => ⟨h.1.1, ⟨h.1.2, h.2.2⟩, fun _ => h.2.1⟩,
      fun h => ⟨⟨h.1, h.2.1.1⟩, h.2.2 hl, h.2.1.2⟩⟩

/-- The factorization at a newly allowed vertex `v`. -/
theorem walkSet_insert {S : Set V} {v i j : V} {l : List E}
    (hl : l ∈ walkSet src tgt (insert v S) i j) :
    l ∈ walkSet src tgt S i j ∨ ∃ a ∈ walkSet src tgt S i v, ∃ ls : List (List E),
      (∀ c ∈ ls, c ∈ walkSet src tgt S v v ∧ c ≠ []) ∧ ∃ b ∈ walkSet src tgt S v j,
        l = a ++ ls.flatten ++ b := by
  induction l generalizing i with
  | nil => exact Or.inl ⟨hl.1, by simp⟩
  | cons e l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := cons_mem_walkSet.1 hl
    rcases eq_or_ne l [] with rfl | hnil
    · exact Or.inl (cons_mem_walkSet.2 ⟨h₁, nil_mem_walkSet.2 (nil_mem_walkSet.1 h₂), by simp⟩)
    have hv := h₃ hnil
    rcases ih h₂ with h | ⟨a, ha, ls, hls, b, hb, rfl⟩
    · by_cases hte : tgt e = v
      · refine Or.inr ⟨[e], cons_mem_walkSet.2 ⟨h₁, nil_mem_walkSet.2 hte, by simp⟩, [],
          by simp, l, hte ▸ h, by simp⟩
      · exact Or.inl (cons_mem_walkSet.2 ⟨h₁, h, fun _ => hv.resolve_left hte⟩)
    · by_cases hte : tgt e = v
      · have he : [e] ∈ walkSet src tgt S i v :=
          cons_mem_walkSet.2 ⟨h₁, nil_mem_walkSet.2 hte, by simp⟩
        rcases eq_or_ne a [] with rfl | ha0
        · exact Or.inr ⟨[e], he, ls, hls, b, hb, by simp⟩
        · refine Or.inr ⟨[e], he, a :: ls, ?_, b, hb, by simp⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨hte ▸ ha, ha0⟩, hls⟩
      · exact Or.inr ⟨e :: a, cons_mem_walkSet.2 ⟨h₁, ha, fun _ => hv.resolve_left hte⟩, ls, hls,
          b, hb, by simp⟩

/-- With no intermediate vertices a walk has at most one edge. -/
theorem walkSet_empty_subset (i j : V) :
    walkSet src tgt ∅ i j ⊆ {l | l.length ≤ 1} := by
  rintro (_ | ⟨e, _ | ⟨e', l⟩⟩) hl
  · simp
  · simp
  · exact absurd ((cons_mem_walkSet.1 hl).2.2 (by simp)) (notMem_empty _)

variable {G : Type*} [Group G] (lab : E → G)

/-- The product of the labels along a list of edges. -/
def wprod (l : List E) : G := (l.map lab).prod

/-- The product of the labels along a concatenation of walks is the product of the products. -/
theorem wprod_split (a : List E) (ls : List (List E)) (b : List E) :
    wprod lab (a ++ ls.flatten ++ b) = wprod lab a * (ls.map (wprod lab)).prod * wprod lab b := by
  simp only [wprod, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
    List.map_map, mul_assoc]
  rfl

variable [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- Walks in a finite graph whose nonempty closed walks have products greater than the identity
have well-ordered products with finitely many walks for each product. -/
theorem goodOn_walks [Finite V] [Finite E]
    (hcyc : ∀ v c, IsWalk src tgt v c v → c ≠ [] → 1 < wprod lab c) (i j : V) :
    GoodOn {l | IsWalk src tgt i l j} (wprod lab) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ T : Finset V, ∀ i j, GoodOn (walkSet src tgt (T : Set V) i j) (wprod lab) by
    refine (h Finset.univ i j).subset fun l hl => ⟨hl, by simp⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro i j
    simpa using GoodOn.of_finite (wprod lab)
      ((List.finite_length_le E 1).subset (walkSet_empty_subset i j))
  | insert v T _ ih =>
    intro i j
    rw [Finset.coe_insert]
    have hL : GoodOn {c | c ∈ walkSet src tgt (T : Set V) v v ∧ c ≠ []} (wprod lab) :=
      (ih v v).subset fun c hc => hc.1
    have hP := ((ih i v).prod (hL.lists fun c hc => hcyc v c hc.1.1 hc.2)).prod (ih v j)
    have hQ := hP.of_image (fun z => z.1.1 ++ z.1.2.flatten ++ z.2) subset_rfl
      fun z _ => wprod_split lab z.1.1 z.1.2 z.2
    refine ((ih i j).union hQ).subset fun l hl => ?_
    rcases walkSet_insert hl with h | ⟨a, ha, ls, hls, b, hb, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨((a, ls), b), ⟨⟨ha, hls⟩, hb⟩, rfl⟩

end SkewFields
