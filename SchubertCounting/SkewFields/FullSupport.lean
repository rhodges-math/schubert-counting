module

public import SchubertCounting.SkewFields.CanonicalOrder
public import SchubertCounting.SkewFields.CanonicalTestComplete
public import SchubertCounting.SkewFields.CanonicalComputeSpec

/-! # Supports and canonical forms for the order `≺`

With the order `≺ = SkewFields.wordLt φ lt` on words:

* Data passing the test have well-ordered group support with finite multiplicities
  (`SkewFields.canonTest_goodOn`), by the cycle property of the state order.
* A represented function with well-ordered group support whose support words have distinct
  products (for the free group: it vanishes on unreduced words) has well-ordered prefixes with
  nonzero derivative (`SkewFields.wellFounded_rep_of_isPWO`), so its full canonical form is
  computed by `SkewFields.canonForm` (`SkewFields.canonForm_isFullCanon_of_isPWO`).
-/

@[expose] public section

namespace SkewFields

open Matrix

variable {A K G : Type*} [Field K] [Group G] [LinearOrder G] {n : ℕ}
  {φ : A → G} {lt : A → A → Prop} [IsStrictTotalOrder A lt]

/-- The order `≺` on words is decidable. -/
instance wordLt.decidableRel [DecidableEq A] [DecidableRel lt] : DecidableRel (wordLt φ lt) :=
  fun u v => by unfold wordLt; infer_instance

variable [MulLeftMono G] [MulRightMono G]

/-- The cycle property of the state order for `≺`. -/
theorem cycle_of_stateOrder_wordLt {M : A → Matrix (Fin n) (Fin n) K} {p : Fin n → List A}
    (hst : ∀ ℓ i j, M ℓ i j ≠ 0 → p j = p i ++ [ℓ] ∨ wordLt φ lt (p j) (p i ++ [ℓ]))
    (v : Fin n) (c : List (RepEdge M)) (hc : IsWalk RepEdge.src RepEdge.tgt v c v)
    (hne : c ≠ []) : 1 < wordProd φ (c.map RepEdge.letter) :=
  cycle_of_stateOrder (r := wordLt φ lt) (fun _ _ w h => wordLt_append_right h w) hst φ
    (fun u _ hw h => wordLt_append_of_prod_le_one u hw h) v c hc hne

/-- Data passing the test for full canonical representations give a function with well-ordered group
support and finite multiplicities. -/
theorem canonTest_goodOn [Finite A] [DecidableEq A] [DecidableRel lt] [DecidableEq K]
    {letters : List A} (hl : ∀ ℓ, ℓ ∈ letters) {inv : A → A} {p : Fin n → List A}
    {α β : Fin n → K} {M : A → Matrix (Fin n) (Fin n) K}
    (h : canonTest letters inv (wordLt φ lt) p α M β = true) :
    GoodOn {w | (α ᵥ* (w.map M).prod) ⬝ᵥ β ≠ 0} (wordProd φ) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := canonTest_eq_true.1 h
  refine goodOn_support φ α β (cycle_of_stateOrder_wordLt (lt := lt) (p := p) (fun ℓ i j hij => ?_))
  exact (h6 ℓ (hl ℓ) (i, j)).resolve_left hij

/-- A full canonical representation for `≺` has well-ordered group support with finite
multiplicities. -/
theorem IsFullCanon.goodOn_support [Finite A] {f : List A → K} {p : Fin n → List A}
    {α β : Fin n → K} {M : A → Matrix (Fin n) (Fin n) K} (h : IsFullCanon f (wordLt φ lt) p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ wordLt φ lt p q) :
    GoodOn {w | f w ≠ 0} (wordProd φ) := by
  have e : f = fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β := funext h.eval
  rw [e]
  exact SkewFields.goodOn_support φ α β
    (cycle_of_stateOrder_wordLt (lt := lt) fun ℓ i j hij => h.trans_ne_zero hwf hij)

omit [MulLeftMono G] in
/-- Well-ordered group support gives well-ordered prefixes with nonzero derivative, when distinct
support words have distinct products. -/
theorem wellFounded_rep_of_isPWO {α β : Fin n → K} {M : A → Matrix (Fin n) (Fin n) K}
    (hpwo : (wordProd φ '' {w | (α ᵥ* (w.map M).prod) ⬝ᵥ β ≠ 0}).IsPWO)
    (hinj : ∀ u v, (α ᵥ* (u.map M).prod) ⬝ᵥ β ≠ 0 → (α ᵥ* (v.map M).prod) ⬝ᵥ β ≠ 0 →
      wordProd φ u = wordProd φ v → u = v) :
    WellFounded fun p q =>
      (fun s => (α ᵥ* ((p ++ s).map M).prod) ⬝ᵥ β) ≠ 0 ∧ wordLt φ lt p q := by
  obtain ⟨T, hT, hsep⟩ := exists_finite_separating (M := M) α β
  exact wellFounded_of_isPWO (f := fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β)
    (fun _ _ w h => wordLt_append_right h w) hT hsep hpwo
    fun u v hu hv h => wordProd_lt_of_wordLt h (hinj u v hu hv)

omit [MulLeftMono G] in
/-- **Computing the canonical form**: for a represented function with well-ordered group
support whose support words have distinct products, `canonForm` returns its full canonical
representation for `≺`. -/
theorem canonForm_isFullCanon_of_isPWO [DecidableEq A] [DecidableRel lt] [DecidableEq K]
    {letters : List A} (hl : ∀ ℓ, ℓ ∈ letters) {R : ℕ} {α β : Fin R → K}
    {M : A → Matrix (Fin R) (Fin R) K}
    (hpwo : (wordProd φ '' {w | (α ᵥ* (w.map M).prod) ⬝ᵥ β ≠ 0}).IsPWO)
    (hinj : ∀ u v, (α ᵥ* (u.map M).prod) ⬝ᵥ β ≠ 0 → (α ᵥ* (v.map M).prod) ⬝ᵥ β ≠ 0 →
      wordProd φ u = wordProd φ v → u = v) :
    IsFullCanon (fun w => (α ᵥ* (w.map M).prod) ⬝ᵥ β) (wordLt φ lt)
      (canonForm letters (wordLt φ lt) α M β).words
      (canonForm letters (wordLt φ lt) α M β).rep.start
      (canonForm letters (wordLt φ lt) α M β).rep.trans
      (canonForm letters (wordLt φ lt) α M β).rep.term :=
  canonForm_isFullCanon hl (fun _ _ w h => wordLt_append_right h w)
    (wellFounded_rep_of_isPWO hpwo hinj)

end SkewFields
