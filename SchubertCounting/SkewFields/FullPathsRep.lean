module

public import SchubertCounting.SkewFields.FullPathsWalk
public import SchubertCounting.SkewFields.CanonicalProj
public import Mathlib.Data.Nat.Nth
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Interval.Set.Monotone

/-! # Well-ordered support of a represented function

Let `f(w) = α M_w β` be represented over a field, and let each letter `ℓ` carry a group element
`φ ℓ` of an ordered group `G`. Draw an edge `i → j` labeled `ℓ` for each nonzero `(M_ℓ)ᵢⱼ`
(`SkewFields.RepEdge`).

* Every word with `f w ≠ 0` is spelled by a walk from a state `i` with `αᵢ ≠ 0` to a state `j`
  with `βⱼ ≠ 0` (`SkewFields.exists_walk_of_ne_zero`). Hence, if every nonempty closed walk has
  product greater than the identity, the products of the words in the support of `f` are well
  ordered, with finitely many words for each product (`SkewFields.goodOn_support`).
* The state order gives this cycle property when a nonempty word of product at most the
  identity always makes its extensions earlier (`SkewFields.cycle_of_stateOrder`).
* Conversely, well-ordered support and finitely many separating
  suffixes make the prefixes with nonzero derivative well ordered
  (`SkewFields.wellFounded_of_isPWO`, `SkewFields.wellFounded_rep_of_isPWO`).
-/

@[expose] public section

namespace SkewFields

open Set Matrix Submodule

variable {A K G : Type*} [Field K] [Group G] {n : ℕ}

/-- The edges of a representation: the nonzero transition entries. -/
def RepEdge (M : A → Matrix (Fin n) (Fin n) K) : Type _ :=
  {e : A × Fin n × Fin n // M e.1 e.2.1 e.2.2 ≠ 0}

variable {M : A → Matrix (Fin n) (Fin n) K}

/-- The source state of an edge. -/
def RepEdge.src (e : RepEdge M) : Fin n := e.1.2.1

/-- The target state of an edge. -/
def RepEdge.tgt (e : RepEdge M) : Fin n := e.1.2.2

/-- The letter of an edge. -/
def RepEdge.letter (e : RepEdge M) : A := e.1.1

/-- A representation over a finite alphabet has finitely many edges. -/
instance [Finite A] : Finite (RepEdge M) := Subtype.finite

/-- The product of a word in `G`. -/
def wordProd (φ : A → G) (w : List A) : G := (w.map φ).prod

/-- A nonzero entry of `M_w β` at `i` gives a walk spelling `w` from `i` to a state where `β` is
nonzero. -/
theorem exists_walk_of_mulVec_ne_zero (β : Fin n → K) (w : List A) {i : Fin n}
    (h : ((w.map M).prod *ᵥ β) i ≠ 0) : ∃ l j, IsWalk (RepEdge.src (M := M)) RepEdge.tgt i l j ∧
      β j ≠ 0 ∧ l.map RepEdge.letter = w := by
  induction w generalizing i with
  | nil => exact ⟨[], i, IsWalk.nil i, by simpa using h, rfl⟩
  | cons ℓ w ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, mulVec, dotProduct] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_ne_zero_iff] at hk
    obtain ⟨l, j, hw, hj, hl⟩ := ih hk.2
    refine ⟨⟨(ℓ, i, k), hk.1⟩ :: l, j,
      IsWalk.cons (src := RepEdge.src) (tgt := RepEdge.tgt) (e := ⟨(ℓ, i, k), hk.1⟩) hw, hj, ?_⟩
    exact congrArg (List.cons ℓ) hl

/-- A word with `α M_w β ≠ 0` is spelled by a walk from a state where `α` is nonzero to a state
where `β` is nonzero. -/
theorem exists_walk_of_ne_zero (α β : Fin n → K) {w : List A}
    (h : (α ᵥ* (w.map M).prod) ⬝ᵥ β ≠ 0) : ∃ i l j,
      IsWalk (RepEdge.src (M := M)) RepEdge.tgt i l j ∧ α i ≠ 0 ∧ β j ≠ 0 ∧
        l.map RepEdge.letter = w := by
  rw [← dotProduct_mulVec, dotProduct] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mul_ne_zero_iff] at hi
  obtain ⟨l, j, hw, hj, hl⟩ := exists_walk_of_mulVec_ne_zero β w hi.2
  exact ⟨i, l, j, hw, hi.1, hj, hl⟩

variable [LinearOrder G]

/-- Along a walk the state order gives `p_j ≼ p_i w`. -/
theorem stateOrder_walk {r : List A → List A → Prop} [IsStrictTotalOrder (List A) r]
    (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) {p : Fin n → List A}
    (hst : ∀ ℓ i j, M ℓ i j ≠ 0 → p j = p i ++ [ℓ] ∨ r (p j) (p i ++ [ℓ])) {i j : Fin n}
    {l : List (RepEdge M)} (hl : IsWalk RepEdge.src RepEdge.tgt i l j) :
    p j = p i ++ l.map RepEdge.letter ∨ r (p j) (p i ++ l.map RepEdge.letter) := by
  induction hl with
  | nil => simp
  | @cons e l j _ ih =>
    have he := hst e.1.1 e.1.2.1 e.1.2.2 e.2
    have e' : p e.src ++ (e :: l).map RepEdge.letter =
        (p e.src ++ [e.letter]) ++ l.map RepEdge.letter := by simp [RepEdge.letter]
    rw [e']
    rcases he with he | he
    · rw [← show p e.tgt = p e.src ++ [e.letter] from he]; exact ih
    · have h2 := hR _ _ (l.map RepEdge.letter) he
      rcases ih with ih | ih
      · exact Or.inr (ih ▸ h2)
      · exact Or.inr (_root_.trans ih h2)

/-- The cycle property from the state order. -/
theorem cycle_of_stateOrder {r : List A → List A → Prop} [IsStrictTotalOrder (List A) r]
    (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) {p : Fin n → List A}
    (hst : ∀ ℓ i j, M ℓ i j ≠ 0 → p j = p i ++ [ℓ] ∨ r (p j) (p i ++ [ℓ])) (φ : A → G)
    (hord : ∀ u w, w ≠ [] → wordProd φ w ≤ 1 → r (u ++ w) u) (v : Fin n)
    (c : List (RepEdge M)) (hc : IsWalk RepEdge.src RepEdge.tgt v c v) (hne : c ≠ []) :
    1 < wordProd φ (c.map RepEdge.letter) := by
  have hw : c.map RepEdge.letter ≠ [] := by simpa using hne
  by_contra hle
  have h1 := hord (p v) _ hw (not_lt.1 hle)
  rcases stateOrder_walk hR hst hc with h | h
  · have := congrArg List.length h
    simp only [List.length_append] at this
    exact hw (List.eq_nil_of_length_eq_zero (by omega))
  · exact asymm h h1

omit [Group G] in
/-- The prefixes with nonzero derivative are well ordered when the support of `f` has
well-ordered products, finitely many suffixes separate the derivatives, and `r` refines the
group order on the support. -/
theorem wellFounded_of_isPWO {f : List A → K} {r : List A → List A → Prop}
    [IsStrictTotalOrder (List A) r] (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w))
    {φw : List A → G} {T : Set (List A)} (hT : T.Finite)
    (hsep : ∀ p, (fun s => f (p ++ s)) ≠ 0 → ∃ s ∈ T, f (p ++ s) ≠ 0)
    (hpwo : (φw '' {w | f w ≠ 0}).IsPWO)
    (hφ : ∀ u v, f u ≠ 0 → f v ≠ 0 → r u v → φw u < φw v) :
    WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨q, hq⟩ => ?_⟩
  have hs : ∀ m, ∃ s ∈ T, f (q (m + 1) ++ s) ≠ 0 := fun m => hsep _ (hq m).1
  choose s hsT hs using hs
  have : Finite T := hT.to_subtype
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber fun m => (⟨s m, hsT m⟩ : T)
  have hinf : (Set.ofPred fun m => s m = t).Infinite := by
    refine (Set.infinite_coe_iff.1 ht).mono fun m hm => ?_
    simpa [Subtype.ext_iff] using hm
  have hdec : ∀ m k, r (q (m + k + 1)) (q m) := by
    intro m k
    induction k with
    | zero => exact (hq m).2
    | succ k ih => exact _root_.trans (hq (m + k + 1)).2 ih
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  generalize Nat.nth (fun m => s m = t) = g at hmono hmem
  have hg : ∀ k, f (q (g k + 1) ++ t) ≠ 0 := fun k => by
    have := hs (g k); rwa [hmem k] at this
  obtain ⟨a, b, hab, hle⟩ := hpwo fun k => ⟨φw (q (g k + 1) ++ t), _, hg k, rfl⟩
  have hgab := hmono hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgab
  have hr : r (q (g b + 1)) (q (g a + 1)) := by
    have := hdec (g a + 1) k; rwa [show g a + 1 + k + 1 = g b + 1 by omega] at this
  exact absurd hle (not_le.2 (hφ _ _ (hg b) (hg a) (hR _ _ t hr)))

variable [MulLeftMono G] [MulRightMono G]

/-- Well-ordered support with finite multiplicities: if every nonempty closed
walk has product greater than the identity, the products of the words `w` with `α M_w β ≠ 0` are
well ordered, and each is the product of only finitely many such words. -/
theorem goodOn_support [Finite A] (φ : A → G) (α β : Fin n → K)
    (hcyc : ∀ v c, IsWalk (RepEdge.src (M := M)) RepEdge.tgt v c v → c ≠ [] →
      1 < wordProd φ (c.map RepEdge.letter)) :
    GoodOn {w | (α ᵥ* (w.map M).prod) ⬝ᵥ β ≠ 0} (wordProd φ) := by
  have hlab : ∀ l : List (RepEdge M),
      wprod (fun e => φ e.letter) l = wordProd φ (l.map RepEdge.letter) := fun l => by
    simp [wprod, wordProd, Function.comp_def]
  have hW := GoodOn.biUnion (π := wprod fun e : RepEdge M => φ e.letter)
    (X := fun ij : Fin n × Fin n => {l | IsWalk RepEdge.src RepEdge.tgt ij.1 l ij.2}) Finset.univ
    fun ij _ => goodOn_walks (src := RepEdge.src) (tgt := RepEdge.tgt) _
      (fun v c hc hne => (hlab c).symm ▸ hcyc v c hc hne) ij.1 ij.2
  refine hW.of_image (List.map RepEdge.letter) (fun w hw => ?_) fun l _ => (hlab l).symm
  obtain ⟨i, l, j, hl, -, -, rfl⟩ := exists_walk_of_ne_zero α β hw
  exact ⟨l, mem_biUnion (x := (i, j)) (Finset.mem_coe.2 (Finset.mem_univ _)) hl, rfl⟩

/-- For a represented function, finitely many suffixes separate the derivatives. -/
theorem exists_finite_separating (α : Fin n → K) (β : Fin n → K) :
    ∃ T : Set (List A), T.Finite ∧ ∀ p,
      (fun s => (α ᵥ* ((p ++ s).map M).prod) ⬝ᵥ β) ≠ 0 →
        ∃ s ∈ T, (α ᵥ* ((p ++ s).map M).prod) ⬝ᵥ β ≠ 0 := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ :=
    exists_linearIndependent K (Set.range fun s : List A => (s.map M).prod *ᵥ β)
  have hbfin : b.Finite := hbli.set_finite_of_isNoetherian
  choose! w hw using fun x (hx : x ∈ b) => hbsub hx
  refine ⟨w '' b, hbfin.image w, fun p hp => ?_⟩
  by_contra hall
  simp only [mem_image, exists_exists_and_eq_and, not_exists, not_and, not_not] at hall
  apply hp
  funext s
  have hzero := dotProduct_eq_zero_span (x := α ᵥ* (p.map M).prod) (S := b) (fun x hx => by
    have := hall x hx
    have hwx : ((w x).map M).prod *ᵥ β = x := hw x hx
    rwa [List.map_append, List.prod_append, ← vecMul_vecMul, ← dotProduct_mulVec, hwx]
      at this) ((s.map M).prod *ᵥ β) (hbspan ▸ subset_span ⟨s, rfl⟩)
  rw [Pi.zero_apply, List.map_append, List.prod_append, ← vecMul_vecMul, ← dotProduct_mulVec]
  exact hzero

end SkewFields
