module

public import SchubertCounting.SkewFields.CanonicalSet
public import Mathlib.Data.Matrix.Mul

/-! # Full canonical linear representations

A *full canonical representation* of a word function `f : List A → K` for the order `r`
consists of the canonical words `p₁ ≺ ⋯ ≺ p_r` (`SkewFields.canonSet`), a start row `α`,
a matrix `M_ℓ` for each letter and a terminal column `β`: the coordinates of the derivative
of `f` at the empty word, of the derivatives at the words `pᵢ ℓ`, and the values `f(pⱼ)`, all in
the basis of the derivatives at the `pᵢ`. This is `SkewFields.IsFullCanon`.

* `SkewFields.IsFullCanon.eval`: the data represent `f`, i.e. `f(w) = α M_w β` with
  `M_w = M_{w₁} ⋯ M_{w_j}` (Fliess, in this basis).
* `SkewFields.IsFullCanon.start_ne_zero`, `SkewFields.IsFullCanon.trans_ne_zero`: the state
  order, `αᵢ ≠ 0 ⇒ pᵢ ≼ ε` and `(M_ℓ)ᵢⱼ ≠ 0 ⇒ pⱼ ≼ pᵢ ℓ`, when `r` is well founded on
  the prefixes with nonzero derivative.
* `SkewFields.IsFullCanon.coord_unique`: the coordinates are unique.
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix

variable {A K : Type*} [Field K] {n : ℕ}

/-- The full canonical representation of `f` for the order `r`: increasing canonical
words `p`, the start row `α` (coordinates of `f`), the transitions `M ℓ` (row `i` = coordinates of
the derivative at `pᵢ ℓ`) and the terminal column `β` (`βⱼ = f(pⱼ)`). -/
structure IsFullCanon (f : List A → K) (r : List A → List A → Prop) (p : Fin n → List A)
    (α : Fin n → K) (M : A → Matrix (Fin n) (Fin n) K) (β : Fin n → K) : Prop where
  lt : ∀ i j, i < j → r (p i) (p j)
  range : Set.range p = canonSet f r
  start : ∀ s, f s = ∑ i, α i * f (p i ++ s)
  trans : ∀ ℓ i s, f (p i ++ ℓ :: s) = ∑ j, M ℓ i j * f (p j ++ s)
  term : ∀ j, β j = f (p j)

variable {f : List A → K} {r : List A → List A → Prop} {p : Fin n → List A} {α : Fin n → K}
  {M : A → Matrix (Fin n) (Fin n) K} {β : Fin n → K}

namespace IsFullCanon

/-- The derivative at any word, in the canonical basis: its coordinates are `α M_w`. -/
theorem deriv_eq (h : IsFullCanon f r p α M β) (w s : List A) :
    f (w ++ s) = ∑ i, (α ᵥ* (w.map M).prod) i * f (p i ++ s) := by
  induction w using List.reverseRecOn generalizing s with
  | nil => simpa using h.start s
  | append_singleton w ℓ ih =>
    rw [List.append_assoc, List.singleton_append, ih, List.map_append, List.prod_append,
      ← vecMul_vecMul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [h.trans, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [vecMul, dotProduct, Finset.sum_mul, mul_assoc]

/-- The data represent `f`: `f(w) = α M_w β`. -/
theorem eval (h : IsFullCanon f r p α M β) (w : List A) :
    f w = (α ᵥ* (w.map M).prod) ⬝ᵥ β := by
  have := h.deriv_eq w []
  simp only [List.append_nil] at this
  rw [this, dotProduct]
  simp [h.term]

/-- The canonical words of a full canonical representation are distinct. -/
theorem injective [IsStrictTotalOrder (List A) r] (h : IsFullCanon f r p α M β) :
    Function.Injective p := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact irrefl_of r _ (hij ▸ h.lt i j hl)
  · exact irrefl_of r _ (hij ▸ h.lt j i hl)

/-- The derivatives at the canonical words are linearly independent. -/
theorem linearIndependent [IsStrictTotalOrder (List A) r] (h : IsFullCanon f r p α M β) :
    LinearIndependent K (fun i (s : List A) => f (p i ++ s)) := by
  have hmem : ∀ i, p i ∈ canonSet f r := fun i => h.range ▸ ⟨i, rfl⟩
  have := (linearIndependent_canonSet (f := f) (r := r)).comp (fun i => ⟨p i, hmem i⟩)
    (fun i j hij => h.injective (congrArg Subtype.val hij))
  exact this

/-- Coordinates in the canonical basis are unique. -/
theorem coord_unique [IsStrictTotalOrder (List A) r] (h : IsFullCanon f r p α M β)
    {c d : Fin n → K} (hcd : ∀ s, ∑ i, c i * f (p i ++ s) = ∑ i, d i * f (p i ++ s)) : c = d := by
  have hli := Fintype.linearIndependent_iff.1 h.linearIndependent (c - d)
  funext i
  have := hli (by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [hcd s, sub_self]) i
  simpa [sub_eq_zero] using this

/-- If a derivative lies in the span of the derivatives at the canonical words satisfying `P`,
its coordinates vanish outside `P`. -/
theorem coord_support [IsStrictTotalOrder (List A) r] (h : IsFullCanon f r p α M β)
    (P : Fin n → Prop) [DecidablePred P] {c : Fin n → K} {x : List A → K}
    (hx : ∀ s, x s = ∑ i, c i * f (p i ++ s))
    (hspan : x ∈ span K (Set.range fun i : {i // P i} => fun s => f (p i.1 ++ s))) (i : Fin n)
    (hi : c i ≠ 0) : P i := by
  obtain ⟨d, hd⟩ := (mem_span_range_iff_exists_fun K).1 hspan
  let d' : Fin n → K := fun i => if hP : P i then d ⟨i, hP⟩ else 0
  have hcd : c = d' := by
    refine h.coord_unique fun s => ?_
    rw [← hx s, ← hd]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    have h1 : ∀ x : {i // P i}, d' x * f (p x ++ s) = d x * f (p x ++ s) := fun x => by
      simp [d', x.2]
    have h2 : ∀ x : {i // ¬ P i}, d' x * f (p x ++ s) = 0 := fun x => by simp [d', x.2]
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
  by_contra hP
  exact hi (by rw [hcd]; simp [d', hP])

/-- The derivatives at canonical words no later than `q` are the derivatives at the states with
`pᵢ ≼ q`. -/
theorem span_le_eq (h : IsFullCanon f r p α M β) (q : List A) :
    (fun (p : List A) (s : List A) => f (p ++ s)) '' {x | x ∈ canonSet f r ∧ (x = q ∨ r x q)} =
      Set.range fun i : {i // p i = q ∨ r (p i) q} => fun s => f (p i.1 ++ s) := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨y, ⟨hy, hyq⟩, rfl⟩
    rw [← h.range] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨i, hyq, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨p i, ⟨h.range ▸ ⟨i, rfl⟩, hi⟩, rfl⟩

variable [IsStrictTotalOrder (List A) r]

/-- The state order for the start: `αᵢ ≠ 0 ⇒ pᵢ ≼ ε`. -/
theorem start_ne_zero (h : IsFullCanon f r p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q) {i : Fin n}
    (hi : α i ≠ 0) : p i = [] ∨ r (p i) [] := by
  classical
  have hspan := deriv_mem_span_canonSet hwf []
  rw [h.span_le_eq] at hspan
  exact h.coord_support (fun i => p i = [] ∨ r (p i) []) (x := fun s => f ([] ++ s))
    (fun s => by simpa using h.start s) hspan i hi

/-- The state order for the transitions: `(M_ℓ)ᵢⱼ ≠ 0 ⇒ pⱼ ≼ pᵢ ℓ`. -/
theorem trans_ne_zero (h : IsFullCanon f r p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ r p q) {ℓ : A} {i j : Fin n}
    (hij : M ℓ i j ≠ 0) : p j = p i ++ [ℓ] ∨ r (p j) (p i ++ [ℓ]) := by
  classical
  have hspan := deriv_mem_span_canonSet hwf (p i ++ [ℓ])
  rw [h.span_le_eq] at hspan
  exact h.coord_support (fun j => p j = p i ++ [ℓ] ∨ r (p j) (p i ++ [ℓ]))
    (x := fun s => f (p i ++ [ℓ] ++ s)) (fun s => by simpa using h.trans ℓ i s) hspan j hij

end IsFullCanon

end SkewFields
