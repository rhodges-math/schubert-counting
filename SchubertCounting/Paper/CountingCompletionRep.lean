module

public import SchubertCounting.Paper.CountingCompletionRule
public import SchubertCounting.SkewFields.FullFree

/-!
# The representation of the completion

The completion rule is implemented by a finite linear representation. Its states are
the new states `p₁, …, p_N` (the retained prefixes) and the states of a representation `O` of the
old basis (`bᵢ(s) = oᵢ O_s β_O`, the full representations of the old basis functions in direct
sum). The row of the expression at a prefix `q` (`Counting.exprRow`) is the unit row of the state
`q` if `q` is a new state; otherwise it carries the coefficients of the new states and, on the old
states, the combination `∑ᵢ cᵢ oᵢ` (entering an old function means applying it to the remaining
suffix). The start is the expression at `ε`, the transition on `ℓ` from the new state `p` is the
expression at `p ℓ`, the old states keep their transitions, and there are no transitions back to
the new states (`Counting.complRep`).

* `Counting.complRep_mulVec`, `Counting.complRep_eval`: the new states compute the values
  `Counting.newVal` of the canonical completion and the start computes `Counting.completionVal`.
* `Counting.complRep_positiveCycles`: the transitions between new states satisfy the state
  order `p_j ≼ p_i ℓ`, so cycles among the new states have positive group product; the same holds
  among the old states, and no cycle meets both.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {ι k τ : Type*} [Field k] [Fintype τ] [DecidableEq τ] {m N : ℕ}

section Rep

variable (O : LinRep k (ι × Bool) τ) (o : Fin m → τ → k) (ps : Fin N → Word ι)
  (coef : Word ι → Fin m ⊕ Word ι →₀ k)

/-- The function of a row `y` of the old summand: `s ↦ y O_s β_O`. -/
def oldFun (y : τ → k) (s : Word ι) : k := y ⬝ᵥ (O.mat s *ᵥ O.term)

/-- The new states as a predicate: `q` is one of `p₁, …, p_N`. -/
def IsNewState (q : Word ι) : Prop := ∃ j, ps j = q

open Classical in
/-- The row of the expression at `q`: the unit row of the new state `q` if `q` is a new state;
otherwise the coefficients `c_q(p_j)` on the new states and `∑ᵢ c_q(i) oᵢ` on the old states. -/
noncomputable def exprRow (q : Word ι) : Fin N ⊕ τ → k :=
  if h : IsNewState ps q then Pi.single (Sum.inl h.choose) 1
  else Sum.elim (fun j => coef q (Sum.inr (ps j))) fun x => ∑ i, coef q (Sum.inl i) * o i x

/-- **The representation of the completion** with new states `ps`, expressions `coef`, prescribed
coefficients `f` below the cutoff `δ`, and old summand `O` with start rows `oᵢ`. -/
noncomputable def complRep (ρ : Word ι → ℤ) (δ : ℤ) (f : Word ι → k) :
    LinRep k (ι × Bool) (Fin N ⊕ τ) where
  start := exprRow o ps coef []
  trans ℓ := Matrix.of fun x => Sum.elim (fun j => exprRow o ps coef (ps j ++ [ℓ]))
    (fun x' => Sum.elim 0 (O.trans ℓ x')) x
  term := Sum.elim (fun j => if ρ (ps j) < δ then f (ps j) else 0) O.term

variable {O o ps coef}

/-- The expression row read against the values of the states is the expression read at `s`. -/
theorem exprRow_dotProduct (hps : Function.Injective ps)
    (hsupp : ∀ q p', coef q (Sum.inr p') ≠ 0 → IsNewState ps p') (V : Word ι → Word ι → k)
    (s q : Word ι) :
    exprRow o ps coef q ⬝ᵥ Sum.elim (fun j => V (ps j) s) (O.mat s *ᵥ O.term) =
      exprAt (fun i => oldFun O (o i)) (IsNewState ps) coef V q s := by
  classical
  unfold exprRow exprAt
  by_cases h : IsNewState ps q
  · rw [dite_eq_left h, ite_eq_left h, single_dotProduct, one_mul, Sum.elim_inl, h.choose_spec]
  · rw [dite_eq_right h, ite_eq_right h]
    have hsub : (coef q).support ⊆ Finset.univ.disjSum (Finset.univ.image ps) := by
      intro x hx
      rw [Finset.mem_disjSum]
      rcases x with i | p'
      · exact Or.inl ⟨i, Finset.mem_univ _, rfl⟩
      · obtain ⟨j, rfl⟩ := hsupp q p' (Finsupp.mem_support_iff.1 hx)
        exact Or.inr ⟨ps j, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
    rw [Finsupp.sum_of_support_subset _ hsub
      (fun x c => c * Sum.elim (fun i => oldFun O (o i) s) (fun p' => V p' s) x)
      (fun _ _ => zero_mul _), Finset.sum_disjSum,
      Finset.sum_image (fun i _ j _ h => hps h), dotProduct, Fintype.sum_sum_type, add_comm]
    simp only [Sum.elim_inl, Sum.elim_inr, oldFun, dotProduct, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]

variable {ρ : Word ι → ℤ} {δ : ℤ} {f : Word ι → k}

/-- **The states compute the values of the canonical completion**: the new state `p_j` reads
`newVal p_j` and the old states read the old summand. -/
theorem complRep_mulVec (hps : Function.Injective ps)
    (hsupp : ∀ q p', coef q (Sum.inr p') ≠ 0 → IsNewState ps p') (s : Word ι) :
    (complRep O o ps coef ρ δ f).mat s *ᵥ (complRep O o ps coef ρ δ f).term =
      Sum.elim (fun j => newVal ρ δ f (fun i => oldFun O (o i)) (IsNewState ps) coef (ps j) s)
        (O.mat s *ᵥ O.term) := by
  induction s with
  | nil =>
    rw [LinRep.mat_nil, one_mulVec, LinRep.mat_nil, one_mulVec]
    funext x
    rcases x with j | x
    · simp [complRep, newVal_nil]
    · rfl
  | cons ℓ s ih =>
    rw [LinRep.mat_cons, ← mulVec_mulVec, ih, LinRep.mat_cons, ← mulVec_mulVec]
    funext x
    rcases x with j | x
    · rw [Sum.elim_inl, newVal_cons, ← exprRow_dotProduct hps hsupp]
      rfl
    · simp only [Sum.elim_inr, mulVec, dotProduct, Fintype.sum_sum_type, complRep,
        Matrix.of_apply, Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

/-- **The representation computes the completion** of the canonical completion (before the reduction
filter). -/
theorem complRep_eval (hps : Function.Injective ps)
    (hsupp : ∀ q p', coef q (Sum.inr p') ≠ 0 → IsNewState ps p') (w : Word ι) :
    (complRep O o ps coef ρ δ f).eval w =
      completionVal ρ δ f (fun i => oldFun O (o i)) (IsNewState ps) coef w := by
  rw [LinRep.eval, complRep_mulVec hps hsupp, completionVal, ← exprRow_dotProduct hps hsupp]
  rfl

end Rep

section Cycles

variable [LinearOrder ι] [WellFoundedLT ι] (a : ι → ℤ)
  {O : LinRep k (ι × Bool) τ} {o : Fin m → τ → k} {ps : Fin N → Word ι}
  {coef : Word ι → Fin m ⊕ Word ι →₀ k} {ρ : Word ι → ℤ} {δ : ℤ} {f : Word ι → k}

omit [Fintype τ] in
/-- The transitions between new states satisfy the state order `p_j ≼ p_i ℓ`. -/
theorem complRep_stateOrder (horder : ∀ q p', coef q (Sum.inr p') ≠ 0 → wordPrec a p' q)
    {ℓ : ι × Bool} {i j : Fin N} (h : (complRep O o ps coef ρ δ f).trans ℓ (.inl i) (.inl j) ≠ 0) :
    ps j = ps i ++ [ℓ] ∨ wordPrec a (ps j) (ps i ++ [ℓ]) := by
  classical
  simp only [complRep, Matrix.of_apply, Sum.elim_inl, exprRow] at h
  split_ifs at h with hq
  · rw [Pi.single_apply] at h
    split_ifs at h with he
    · left
      rw [Sum.inl.inj he]
      exact hq.choose_spec
    · exact absurd rfl h
  · exact Or.inr (horder _ _ h)

omit [Fintype τ] [LinearOrder ι] [WellFoundedLT ι] in
/-- Walks starting at an old state stay among the old states. -/
theorem complRep_walk_inr {x : τ} {w : Word ι} {z : Fin N ⊕ τ}
    (h : LWalk (complRep O o ps coef ρ δ f).Edge (.inr x) w z) :
    ∃ y, z = .inr y ∧ LWalk O.Edge x w y := by
  generalize hu : (Sum.inr x : Fin N ⊕ τ) = u at h
  induction h generalizing x with
  | nil v => exact ⟨x, hu.symm, .nil x⟩
  | @cons u v z ℓ s e _ ih =>
    subst hu
    rcases v with j | y
    · exact absurd rfl e
    · obtain ⟨y', rfl, hw⟩ := ih rfl
      exact ⟨y', rfl, .cons e hw⟩

omit [Fintype τ] [LinearOrder ι] [WellFoundedLT ι] in
/-- Walks between new states stay among the new states. -/
theorem complRep_walk_inl {i j : Fin N} {w : Word ι}
    (h : LWalk (complRep O o ps coef ρ δ f).Edge (.inl i) w (.inl j)) :
    LWalk (LinRep.ofData (0 : Fin N → k)
      (fun ℓ i' j' => (complRep O o ps coef ρ δ f).trans ℓ (.inl i') (.inl j')) 0).Edge i w j := by
  generalize hu : (Sum.inl i : Fin N ⊕ τ) = u at h
  generalize hv : (Sum.inl j : Fin N ⊕ τ) = v at h
  induction h generalizing i with
  | nil v' =>
    subst hu
    have e := Sum.inl.inj hv
    subst e
    exact .nil _
  | @cons u v' z ℓ s e hw ih =>
    subst hu hv
    rcases v' with i' | y
    · exact .cons e (ih rfl rfl)
    · obtain ⟨y', hy, -⟩ := complRep_walk_inr hw
      exact absurd hy (by simp)

omit [Fintype τ] in
/-- **Positive cycles**: every nonempty closed walk of the representation of the
completion spells a word of positive group product, if the old summand has positive cycles and every
new state in an expression at `q` is earlier than `q`. -/
theorem complRep_positiveCycles (hO : O.PositiveCycles a)
    (horder : ∀ q p', coef q (Sum.inr p') ≠ 0 → wordPrec a p' q) :
    (complRep O o ps coef ρ δ f).PositiveCycles a := by
  intro z w hw hc
  rcases z with i | x
  · exact positiveCycles_of_stateOrder a (p := ps) (α := 0) (β := 0)
      (fun ℓ i j h => complRep_stateOrder a horder h) i w hw (complRep_walk_inl hc)
  · obtain ⟨y, hy, hw'⟩ := complRep_walk_inr hc
    cases hy
    exact hO x w hw hw'

end Cycles

end Counting
