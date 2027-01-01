module

public import SchubertCounting.Paper.CountingTriangleLatticeCost
public import SchubertCounting.Paper.CountingGenericDeodhar

/-! # Sequences of pivot reflections at omitted positions

A reflection is recorded as a triple `(l, r, x)`: it replaces the entries `a_l, a_r` of a
vector by `R_x(a_l, a_r) = (a_r - x, a_l + x)`, as in (4.14), and its second increment is
the change `η = (a_l + x) - a_r` of the second entry. Lemma 4.41 applies these reflections
at the omitted positions of a distinguished subexpression, in the positions
`γ_{(j-1)}(i_j), γ_{(j-1)}(i_j + 1)`. This file defines the sequences, proves that applying
the same reflections in reverse order retraces the sequence with negated second increments,
and computes the edge contribution (4.18) of a single reflection.
-/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

/-- The reflection `R_x` of (4.14) applied to the entries in positions `l, r`. -/
def reflectAt (l r : ι) (x : V) (a : ι → V) : ι → V :=
  Function.update (Function.update a l (a r - x)) r (a l + x)

/-- The second increment `b₂ - a₂` of a reflection. -/
def reflectIncrement (l r : ι) (x : V) (a : ι → V) : V :=
  a l + x - a r

/-- The vector after a sequence of reflections. -/
def reflectSeq : List (ι × ι × V) → (ι → V) → ι → V
  | [], a => a
  | p :: ps, a => reflectSeq ps (reflectAt p.1 p.2.1 p.2.2 a)

/-- The list of second increments along a sequence of reflections. -/
def reflectIncrements : List (ι × ι × V) → (ι → V) → List V
  | [], _ => []
  | p :: ps, a =>
      reflectIncrement p.1 p.2.1 p.2.2 a :: reflectIncrements ps (reflectAt p.1 p.2.1 p.2.2 a)

section Basic

variable {l r : ι} (x : V) (a : ι → V)

/-- The first entry after the reflection `R_x`. -/
theorem reflectAt_left (h : l ≠ r) : reflectAt l r x a l = a r - x := by
  rw [reflectAt, Function.update_of_ne h, Function.update_self]

/-- The second entry after the reflection `R_x`. -/
theorem reflectAt_right : reflectAt l r x a r = a l + x := by
  rw [reflectAt, Function.update_self]

/-- The other entries are unchanged by the reflection. -/
theorem reflectAt_other {k : ι} (hl : k ≠ l) (hr : k ≠ r) : reflectAt l r x a k = a k := by
  rw [reflectAt, Function.update_of_ne hr, Function.update_of_ne hl]

/-- Each reflection is an involution. -/
theorem reflectAt_reflectAt (h : l ≠ r) : reflectAt l r x (reflectAt l r x a) = a := by
  funext k
  by_cases hl : k = l
  · subst k
    rw [reflectAt_left x _ h, reflectAt_right, add_sub_cancel_right]
  by_cases hr : k = r
  · subst k
    rw [reflectAt_right, reflectAt_left x _ h, sub_add_cancel]
  rw [reflectAt_other x _ hl hr, reflectAt_other x _ hl hr]

/-- The reflection back has the negated second increment. -/
theorem reflectIncrement_reflectAt (h : l ≠ r) :
    reflectIncrement l r x (reflectAt l r x a) = -reflectIncrement l r x a := by
  rw [reflectIncrement, reflectIncrement, reflectAt_left x _ h, reflectAt_right]
  abel

/-- A reflection is a pivot exchange with increments `x` and its second increment. -/
def reflectAtExchange (h : l ≠ r) :
    PivotExchange a (reflectAt l r x a) x (reflectIncrement l r x a) where
  left := l
  right := r
  distinct := h
  left_xi := reflectAt_left x a h
  right_xi := reflectAt_right x a
  left_eta := by rw [reflectAt_left x a h, reflectIncrement]; abel
  right_eta := by rw [reflectAt_right, reflectIncrement]; abel
  fixed k hl hr := reflectAt_other x a hl hr

/-- A pivot exchange at the positions `l, r` is the reflection `R_x` there. -/
theorem PivotExchange.eq_reflectAt {b : ι → V} {ξ η : V} (e : PivotExchange a b ξ η) :
    b = reflectAt e.left e.right ξ a := by
  funext k
  by_cases hl : k = e.left
  · subst k
    rw [e.left_xi, reflectAt_left ξ a e.distinct]
  by_cases hr : k = e.right
  · subst k
    rw [e.right_xi, reflectAt_right]
  rw [e.fixed k hl hr, reflectAt_other ξ a hl hr]

end Basic

/-- Applying a concatenation of reflections applies them one list after the other. -/
theorem reflectSeq_append (ps qs : List (ι × ι × V)) (a : ι → V) :
    reflectSeq (ps ++ qs) a = reflectSeq qs (reflectSeq ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact ih _

/-- The second increments along a concatenation of reflections. -/
theorem reflectIncrements_append (ps qs : List (ι × ι × V)) (a : ι → V) :
    reflectIncrements (ps ++ qs) a =
      reflectIncrements ps a ++ reflectIncrements qs (reflectSeq ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons _) (ih _)

/-- Applying the same reflections in reverse order retraces the sequence of vectors, and the
second increments are the negatives of the original ones, in reverse order. -/
theorem reflectSeq_reverse (ps : List (ι × ι × V)) (hps : ∀ p ∈ ps, p.1 ≠ p.2.1)
    (a : ι → V) :
    reflectSeq ps.reverse (reflectSeq ps a) = a ∧
      reflectIncrements ps.reverse (reflectSeq ps a) =
        ((reflectIncrements ps a).map (fun v => -v)).reverse := by
  induction ps generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have hp : p.1 ≠ p.2.1 := hps p List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      (reflectAt p.1 p.2.1 p.2.2 a)
    refine ⟨?_, ?_⟩
    · simp only [List.reverse_cons, reflectSeq_append, reflectSeq, h1,
        reflectAt_reflectAt _ _ hp]
    · simp only [List.reverse_cons, reflectIncrements_append, reflectSeq, h1, h2,
        reflectIncrements, reflectIncrement_reflectAt _ _ hp, List.map_cons]

/-- The reflections of Lemma 4.41: along a word and a distinguished subexpression, read from
the current permutation `σ = γ_{(j-1)}`, each omitted letter `s_i` gives the reflection at
`σ(i), σ(i + 1)` by the next value of `xs`. -/
def omissionReflections {n : ℕ} : Equiv.Perm (Fin n) → List (Fin (n - 1)) →
    List DeodharStep → List V → List (Fin n × Fin n × V)
  | _, [], _, _ => []
  | _, _ :: _, [], _ => []
  | σ, i :: word, .up :: steps, xs => omissionReflections (σ * adjSwap i) word steps xs
  | σ, i :: word, .down :: steps, xs => omissionReflections (σ * adjSwap i) word steps xs
  | _, _ :: _, .stay :: _, [] => []
  | σ, i :: word, .stay :: steps, x :: xs =>
      (σ (letterLeft i), σ (letterRight i), x) :: omissionReflections σ word steps xs

omit [AddCommGroup V] in
/-- The two positions of each reflection are distinct. -/
theorem omissionReflections_distinct {n : ℕ} (σ : Equiv.Perm (Fin n))
    (word : List (Fin (n - 1))) (steps : List DeodharStep) (xs : List V) :
    ∀ p ∈ omissionReflections σ word steps xs, p.1 ≠ p.2.1 := by
  induction word generalizing σ steps xs with
  | nil => simp [omissionReflections]
  | cons i word ih =>
    cases steps with
    | nil => simp [omissionReflections]
    | cons s steps =>
      cases s with
      | up => exact ih _ _ _
      | down => exact ih _ _ _
      | stay =>
        cases xs with
        | nil => simp [omissionReflections]
        | cons x xs =>
          intro p hp
          rw [omissionReflections, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact σ.injective.ne (letterLeft_ne_letterRight i)
          · exact ih σ steps xs p hp

variable [Fintype ι] [Module ℚ V]

/-- **(4.18) for a reflection.** The edge contribution `θ(a, R_x a)` of a reflection is
`x ⊗ η`, with `η` its second increment. -/
theorem pivotStepCost_reflectAt {l r : ι} (h : l ≠ r) (x : V) (a : ι → V) :
    pivotStepCost a (reflectAt l r x a) = x ⊗ₜ[ℚ] reflectIncrement l r x a :=
  (reflectAtExchange x a h).stepCost

end Counting
