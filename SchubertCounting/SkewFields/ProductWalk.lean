module

public import SchubertCounting.SkewFields.Hankel
public import SchubertCounting.SkewFields.WordsCoeff

/-! # Walks in a linear representation and the cycle property

For a linear representation `(α, M, β)` draw an edge `i → j` labelled `ℓ` for each nonzero entry
`(M_ℓ)_{ij}`. `SkewFields.LWalk E u s v` says that the word `s` labels a walk from `u`
to `v` in the labelled graph `E`.

* `SkewFields.LWalk.length_lt`: in a finite graph without nonempty closed walks, every walk is
  shorter than the number of vertices.
* `SkewFields.LinRep.walk_of_mat_ne_zero`: a nonzero entry of `M_w` comes from a walk spelling
  `w`.
* `SkewFields.LinRep.PositiveCycles R a`: every nonempty closed walk spells a word `w` with
  `[w] > 1` at the costs `a` (the property of full canonical representations).
* The pair graph of two representations (`SkewFields.LinRep.pairEdge`) has an edge
  `(i, j) → (i', j')` labelled `ℓ` when `(M_ℓ)_{i i'} ≠ 0` and `(N_{ℓ⁻¹})_{j' j} ≠ 0`: the
  dependency graph of the cancellation matrix. If both factors have positive cycles, it has no
  closed walks (`SkewFields.LinRep.pairEdge_acyclic`), since a closed walk would give closed walks
  of products `g` and `g⁻¹`.
-/

@[expose] public section

namespace SkewFields

open Matrix FreeGroup

/-- Walks spelling a word in a labelled graph. -/
inductive LWalk {V L : Type*} (E : V → L → V → Prop) : V → List L → V → Prop
  | nil (v : V) : LWalk E v [] v
  | cons {u v w : V} {ℓ : L} {s : List L} : E u ℓ v → LWalk E v s w → LWalk E u (ℓ :: s) w

namespace LWalk

variable {V L : Type*} {E : V → L → V → Prop}

/-- Concatenating walks gives a walk. -/
theorem append {u v w : V} {s t : List L} (h₁ : LWalk E u s v) (h₂ : LWalk E v t w) :
    LWalk E u (s ++ t) w := by
  induction h₁ with
  | nil => exact h₂
  | cons e _ ih => exact .cons e (ih h₂)

/-- A walk spelling `s t` splits into a walk spelling `s` and a walk spelling `t`. -/
theorem of_append {u w : V} {s t : List L} (h : LWalk E u (s ++ t) w) :
    ∃ v, LWalk E u s v ∧ LWalk E v t w := by
  induction s generalizing u with
  | nil => exact ⟨u, .nil u, h⟩
  | cons ℓ s ih =>
    cases h with
    | cons e h' =>
      obtain ⟨v, h1, h2⟩ := ih h'
      exact ⟨v, .cons e h1, h2⟩

/-- An edge is a walk spelling its label. -/
theorem singleton {u v : V} {ℓ : L} (e : E u ℓ v) : LWalk E u [ℓ] v := .cons e (.nil v)

/-- A walk spelling one letter is an edge. -/
theorem of_singleton {u v : V} {ℓ : L} (h : LWalk E u [ℓ] v) : E u ℓ v := by
  cases h with
  | cons e h' => cases h'; exact e

/-- The empty walk joins a vertex to itself. -/
theorem eq_of_nil {u v : V} (h : LWalk E u [] v) : u = v := by
  cases h; rfl

/-- Walks persist in a larger graph. -/
theorem mono {E' : V → L → V → Prop} (hE : ∀ u ℓ v, E u ℓ v → E' u ℓ v) {u v : V}
    {s : List L} (h : LWalk E u s v) : LWalk E' u s v := by
  induction h with
  | nil v => exact .nil v
  | cons e _ ih => exact .cons (hE _ _ _ e) ih

/-- In a finite graph without nonempty closed walks, walks are shorter than the number of
vertices. -/
theorem length_lt [Fintype V] (hacyc : ∀ v (t : List L), t ≠ [] → ¬LWalk E v t v) {u w : V}
    {s : List L} (h : LWalk E u s w) : s.length < Fintype.card V := by
  classical
  have key : ∀ {u w : V} {s : List L}, LWalk E u s w → ∃ l : List V,
      l.Nodup ∧ l.length = s.length + 1 ∧ ∀ x ∈ l, ∃ t, LWalk E u t x := by
    intro u w s h
    induction h with
    | nil v =>
      exact ⟨[v], List.nodup_singleton v, rfl, fun x hx => ⟨[], by
        rw [List.mem_singleton.mp hx]; exact .nil v⟩⟩
    | @cons u v w ℓ s e _ ih =>
      obtain ⟨l, hnd, hlen, hreach⟩ := ih
      by_cases hu : u ∈ l
      · obtain ⟨t, ht⟩ := hreach u hu
        exact absurd (LWalk.cons e ht) (hacyc u (ℓ :: t) (List.cons_ne_nil _ _))
      · refine ⟨u :: l, List.nodup_cons.mpr ⟨hu, hnd⟩, by simp [hlen], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨[], .nil x⟩
        · obtain ⟨t, ht⟩ := hreach x hx
          exact ⟨ℓ :: t, .cons e ht⟩
  obtain ⟨l, hnd, hlen, -⟩ := key h
  have := hnd.length_le_card
  omega

end LWalk

namespace LinRep

variable {K L σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- The transition graph: an edge `i → j` labelled `ℓ` for each nonzero entry of `M_ℓ`. -/
def Edge (R : LinRep K L σ) (i : σ) (ℓ : L) (j : σ) : Prop := R.trans ℓ i j ≠ 0

/-- A nonzero entry of `M_w` comes from a walk spelling `w`. -/
theorem walk_of_mat_ne_zero (R : LinRep K L σ) {w : List L} {i j : σ} (h : R.mat w i j ≠ 0) :
    LWalk R.Edge i w j := by
  induction w generalizing i with
  | nil =>
    rw [mat_nil, Matrix.one_apply] at h
    by_cases hij : i = j
    · subst hij; exact .nil i
    · exact absurd (ite_eq_right hij) h
  | cons ℓ w ih =>
    rw [mat_cons, Matrix.mul_apply] at h
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact .cons (left_ne_zero_of_mul ht) (ih (right_ne_zero_of_mul ht))

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]

/-- The cycle property at costs `a`: every nonempty closed walk spells a word `w` with
`[w] > 1`. -/
def PositiveCycles (R : LinRep K (ι × Bool) σ) (a : ι → ℤ) : Prop :=
  ∀ (i : σ) (w : Word ι), w ≠ [] → LWalk R.Edge i w i →
    (1 : CostGroup ι a) < CostGroup.ofFreeGroup a (FreeGroup.mk w)

variable {σ₁ σ₂ : Type*}

/-- The dependency graph of the cancellation matrix on pairs of states: an edge `(i, j) → (i', j')`
labelled `ℓ` when `(M_ℓ)_{i i'} ≠ 0` and `(N_{ℓ⁻¹})_{j' j} ≠ 0`. -/
def pairEdge (R₁ : LinRep K (ι × Bool) σ₁) (R₂ : LinRep K (ι × Bool) σ₂) (x : σ₁ × σ₂)
    (ℓ : ι × Bool) (y : σ₁ × σ₂) : Prop :=
  R₁.trans ℓ x.1 y.1 ≠ 0 ∧ R₂.trans (letterInv ℓ) y.2 x.2 ≠ 0

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The inverse of a one-letter word is the inverse letter. -/
theorem invRev_singleton (ℓ : ι × Bool) : invRev [ℓ] = [letterInv ℓ] := rfl

variable (R₁ : LinRep K (ι × Bool) σ₁) (R₂ : LinRep K (ι × Bool) σ₂)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- Walks of the two factors, the second one reversed, give a walk in the pair graph. -/
theorem pairWalk_of {i i' : σ₁} {j j' : σ₂} {h : Word ι} (h₁ : LWalk R₁.Edge i h i')
    (h₂ : LWalk R₂.Edge j' (invRev h) j) : LWalk (pairEdge R₁ R₂) (i, j) h (i', j') := by
  induction h₁ generalizing j with
  | nil v =>
    rw [show invRev ([] : Word ι) = [] from rfl] at h₂
    rw [h₂.eq_of_nil]; exact .nil _
  | @cons u v w ℓ s e _ ih =>
    rw [invRev_cons, invRev_singleton] at h₂
    obtain ⟨t, ht, ht'⟩ := h₂.of_append
    exact .cons (show pairEdge R₁ R₂ (u, j) ℓ (v, t) from ⟨e, ht'.of_singleton⟩) (ih ht)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- A walk in the pair graph gives walks of the two factors, the second one reversed. -/
theorem walks_of_pairWalk {x y : σ₁ × σ₂} {h : Word ι} (hw : LWalk (pairEdge R₁ R₂) x h y) :
    LWalk R₁.Edge x.1 h y.1 ∧ LWalk R₂.Edge y.2 (invRev h) x.2 := by
  induction hw with
  | nil v => exact ⟨.nil _, .nil _⟩
  | @cons u v w ℓ s e _ ih =>
    refine ⟨.cons e.1 ih.1, ?_⟩
    rw [invRev_cons, invRev_singleton]
    exact ih.2.append (.singleton e.2)

/-- If both factors have positive cycles, the pair graph has no closed walks. -/
theorem pairEdge_acyclic {a : ι → ℤ} (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a)
    (x : σ₁ × σ₂) (t : Word ι) (ht : t ≠ []) : ¬LWalk (pairEdge R₁ R₂) x t x := by
  intro hw
  obtain ⟨w₁, w₂⟩ := walks_of_pairWalk R₁ R₂ hw
  have p₁ := h₁ _ t ht w₁
  have ht' : invRev t ≠ [] := by simpa [invRev] using ht
  have p₂ := h₂ _ (invRev t) ht' w₂
  rw [← FreeGroup.inv_mk, _root_.map_inv, Left.one_lt_inv_iff] at p₂
  exact absurd (p₁.trans p₂) (lt_irrefl _)

end LinRep

end SkewFields
