module

public import SchubertCounting.SkewFields.CanonicalGreedy
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-! # The suffix span of a linear representation

For transition matrices `M ℓ` of size `n` over a field `K` and a terminal column `β`, the
*suffix span* is the span of the columns `M_s β` over all words `s`
(`SkewFields.suffixSpace`). It is computed by starting at `β` and closing the span under left
multiplication by each `M_ℓ`, retaining only independent columns, in `n` rounds of
elimination (`SkewFields.suffixEch`): each round eliminates the current basis followed by its
images under all `M_ℓ`. `SkewFields.spanE_suffixEch` proves that the result spans the suffix
span; the spans increase until they stabilize, which happens within `n` rounds by dimension.

Cost: each round eliminates at most `n (1 + |A|)` vectors of length `n`, so the whole
computation uses `O(|A| n⁴)` field operations.
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix Echelon

variable {A K : Type*} [Field K] {n : ℕ}

/-- The suffix span: the span of the columns `M_s β`. -/
def suffixSpace (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) : Submodule K (Fin n → K) :=
  span K (Set.range fun s : List A => (s.map M).prod *ᵥ β)

/-- One closure step on subspaces: add the images under all transitions. -/
def closeStep (M : A → Matrix (Fin n) (Fin n) K) (V : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) :=
  V ⊔ ⨆ ℓ, V.map (M ℓ).mulVecLin

/-- The closure step is monotone. -/
theorem closeStep_mono (M : A → Matrix (Fin n) (Fin n) K) {V W : Submodule K (Fin n → K)}
    (h : V ≤ W) : closeStep M V ≤ closeStep M W :=
  sup_le_sup h (iSup_mono fun _ => map_mono h)

/-- Iterated closure steps stabilize within `n` steps. -/
theorem closeStep_iterate_stable (M : A → Matrix (Fin n) (Fin n) K) (V₀ : Submodule K (Fin n → K)) :
    closeStep M ((closeStep M)^[n] V₀) = (closeStep M)^[n] V₀ := by
  set V : ℕ → Submodule K (Fin n → K) := fun k => (closeStep M)^[k] V₀ with hV
  have hsucc : ∀ k, V (k + 1) = closeStep M (V k) := fun k => by
    simp only [hV, Function.iterate_succ_apply']
  have hle : ∀ k, V k ≤ V (k + 1) := fun k => by rw [hsucc]; exact le_sup_left
  -- some step is not strict
  have hex : ∃ k ≤ n, V (k + 1) = V k := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hlt : ∀ k ≤ n, V k < V (k + 1) := fun k hk =>
      lt_of_le_of_ne (hle k) fun h => hcon k hk h.symm
    have hrank : ∀ k ≤ n + 1, k ≤ Module.finrank K (V k) := by
      intro k
      induction k with
      | zero => intro; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have := Submodule.finrank_lt_finrank_of_lt (hlt k (by omega))
        have := ih (by omega)
        omega
    have h1 := hrank (n + 1) le_rfl
    have h2 := Submodule.finrank_le (V (n + 1))
    simp at h2
    omega
  obtain ⟨k, hk, hkk⟩ := hex
  have hconst : ∀ j, V (k + j) = V k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, hsucc, ih, ← hsucc, hkk]
  have e1 := hconst (n - k)
  have e2 := hconst (n - k + 1)
  rw [show k + (n - k) = n by omega] at e1
  rw [show k + (n - k + 1) = n + 1 by omega, hsucc] at e2
  change closeStep M (V n) = V n
  rw [e2, e1]

/-- The suffix span is closed under the closure step. -/
theorem suffixSpace_closed (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    closeStep M (suffixSpace M β) = suffixSpace M β := by
  refine le_antisymm (sup_le le_rfl (iSup_le fun ℓ => ?_)) le_sup_left
  rw [suffixSpace, map_span, span_le]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  refine subset_span ⟨ℓ :: s, ?_⟩
  simp [mulVec_mulVec]

/-- The suffix span is the closure of `β` under the closure steps. -/
theorem suffixSpace_eq_iterate (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    (closeStep M)^[n] (K ∙ β) = suffixSpace M β := by
  apply le_antisymm
  · have h0 : K ∙ β ≤ suffixSpace M β := by
      rw [span_singleton_le_iff_mem]
      exact subset_span ⟨[], by simp⟩
    have : ∀ k, (closeStep M)^[k] (K ∙ β) ≤ suffixSpace M β := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← suffixSpace_closed M β]
        exact closeStep_mono M ih
    exact this n
  · set V := (closeStep M)^[n] (K ∙ β)
    have hst := closeStep_iterate_stable M (K ∙ β)
    have hβ : β ∈ V := by
      have : ∀ k, K ∙ β ≤ (closeStep M)^[k] (K ∙ β) := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans le_sup_left
      exact this n (mem_span_singleton_self β)
    have hM : ∀ ℓ v, v ∈ V → M ℓ *ᵥ v ∈ V := by
      intro ℓ v hv
      have hst' : closeStep M V = V := hst
      have h1 : M ℓ *ᵥ v ∈ ⨆ ℓ', V.map (M ℓ').mulVecLin :=
        (le_iSup (fun ℓ' => V.map (M ℓ').mulVecLin) ℓ) (mem_map_of_mem hv)
      have h2 : M ℓ *ᵥ v ∈ closeStep M V := mem_sup_right h1
      rwa [hst'] at h2
    rw [suffixSpace, span_le]
    rintro _ ⟨s, rfl⟩
    induction s with
    | nil => simpa using hβ
    | cons ℓ s ih =>
      simp only [List.map_cons, List.prod_cons, ← mulVec_mulVec]
      exact hM ℓ _ ih

variable [DecidableEq K]

/-- One round of the suffix closure on an echelon list: eliminate its vectors followed by their
images under the transitions of all letters in `letters`. -/
def suffixRound (letters : List A) (M : A → Matrix (Fin n) (Fin n) K)
    (E : List (Entry K n Unit)) : List (Entry K n Unit) :=
  let B := E.map fun e => e.2.1
  (greedy (fun v => (v, ())) [] (B ++ letters.flatMap fun ℓ => B.map fun v => M ℓ *ᵥ v)).1

/-- The echelon list of the suffix span after `k` rounds. -/
def suffixEchAux (letters : List A) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    ℕ → List (Entry K n Unit)
  | 0 => (greedy (fun v => (v, ())) [] [β]).1
  | k + 1 => suffixRound letters M (suffixEchAux letters M β k)

/-- The echelon list of the suffix span: `n` rounds. -/
def suffixEch (letters : List A) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    List (Entry K n Unit) :=
  suffixEchAux letters M β n

omit [DecidableEq K] in
/-- The span of an echelon list is the span of its vectors. -/
theorem spanE_eq_span_map (E : List (Entry K n Unit)) :
    spanE E = span K {x | x ∈ E.map fun e => e.2.1} := by
  rw [spanE]; congr 1; ext x; simp

/-- Every stage of the suffix computation is an echelon list. -/
theorem isEch_suffixEchAux (letters : List A) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    ∀ k, IsEch (suffixEchAux letters M β k)
  | 0 => (greedy_spec _ [β] [] IsEch.nil).1
  | _ + 1 => (greedy_spec _ _ [] IsEch.nil).1

/-- One round of the suffix computation spans the closure step of the previous span. -/
theorem spanE_suffixRound {letters : List A} (hl : ∀ ℓ, ℓ ∈ letters)
    (M : A → Matrix (Fin n) (Fin n) K) (E : List (Entry K n Unit)) :
    spanE (suffixRound letters M E) = closeStep M (spanE E) := by
  rw [suffixRound, (greedy_spec _ _ [] IsEch.nil).2.2, spanE_nil, bot_sup_eq, closeStep,
    spanE_eq_span_map]
  set B := E.map fun e => e.2.1
  have hset : (fun v : Fin n → K => (v, ()).1) ''
      {x | x ∈ B ++ letters.flatMap fun ℓ => B.map fun v => M ℓ *ᵥ v} =
      {x | x ∈ B} ∪ ⋃ ℓ, (M ℓ).mulVecLin '' {x | x ∈ B} := by
    ext x
    simp only [Set.image_id', List.mem_append, List.mem_flatMap, List.mem_map, Set.mem_union,
      Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, mulVecLin_apply]
    constructor
    · rintro (hx | ⟨ℓ, -, v, hv, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨ℓ, v, hv, rfl⟩
    · rintro (hx | ⟨ℓ, v, hv, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨ℓ, hl ℓ, v, hv, rfl⟩
  rw [hset, span_union, span_iUnion]
  congr 1
  refine iSup_congr fun ℓ => ?_
  rw [span_image]

/-- The computed echelon list spans the suffix span. -/
theorem spanE_suffixEch {letters : List A} (hl : ∀ ℓ, ℓ ∈ letters)
    (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    spanE (suffixEch letters M β) = suffixSpace M β := by
  have : ∀ k, spanE (suffixEchAux letters M β k) = (closeStep M)^[k] (K ∙ β) := by
    intro k
    induction k with
    | zero =>
      rw [suffixEchAux, (greedy_spec _ [β] [] IsEch.nil).2.2, spanE_nil, bot_sup_eq]
      simp
    | succ k ih =>
      rw [suffixEchAux, spanE_suffixRound hl, ih, Function.iterate_succ_apply']
  rw [suffixEch, this, suffixSpace_eq_iterate]

/-- The computed basis of the suffix span is an echelon list. -/
theorem isEch_suffixEch (letters : List A) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) :
    IsEch (suffixEch letters M β) :=
  isEch_suffixEchAux letters M β n

end SkewFields
