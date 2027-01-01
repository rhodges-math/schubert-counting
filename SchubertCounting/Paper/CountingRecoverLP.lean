module

public import SchubertCounting.Paper.CountingRecoverSound
public import SchubertCounting.Ellipsoid.Vertices

/-!
# The linear program

For a finite set `V` of points `(k, χ)` (the vertices of `𝒬`), integer costs `Ω` and box bounds
`B_a, B_t`, the program in the variables `(a, t) ∈ ℝ^{d+1}` (the last coordinate is
`t`) has the rows `t − ka ≤ −χΩ` for `(k, χ) ∈ V` and the box `|a_i| ≤ B_a`, `|t| ≤ B_t`. It is the
polyhedron `Counting.lpPoly` of an integer system (`Ellipsoid.polyhedron`).

* `Counting.mem_lpPoly_iff`: the rows read as the inequalities above.
-/

@[expose] public section

namespace Counting

open Finset Ellipsoid

variable {n d : ℕ}

/-- The rows of the program: one for each point of `V`, and the two sides of each box constraint.
-/
abbrev LPRow (V : Finset (Pt n d)) := V ⊕ (Bool × Fin (d + 1))

/-- The box of the program: `|a_i| ≤ B_a`, `|t| ≤ B_t`. -/
def lpBox (d : ℕ) (Ba Bt : ℤ) (j : Fin (d + 1)) : ℤ := if j = Fin.last d then Bt else Ba

/-- The coefficients of the rows of the program in the variables `(a, t)`: `t − ka` for a point
and `±` a coordinate for the box. -/
def lpRow (V : Finset (Pt n d)) : LPRow V → Fin (d + 1) → ℤ
  | .inl p => Fin.lastCases (motive := fun _ => ℤ) 1 fun i => -p.1.1 i
  | .inr (s, k) => fun j => if j = k then (if s then 1 else -1) else 0

/-- The right sides of the rows of the program: `−χΩ` for a point and the box bounds. -/
def lpRhs (V : Finset (Pt n d)) (Ω : LowerPos n → ℤ) (Ba Bt : ℤ) : LPRow V → ℤ
  | .inl p => -∑ e, p.1.2 e * Ω e
  | .inr (_, k) => lpBox d Ba Bt k

/-- The matrix of the program, rows numbered. -/
noncomputable def lpC (V : Finset (Pt n d)) : Fin (Fintype.card (LPRow V)) → Fin (d + 1) → ℤ :=
  fun i => lpRow V ((Fintype.equivFin (LPRow V)).symm i)

/-- The right side of the program, rows numbered. -/
noncomputable def lpB (V : Finset (Pt n d)) (Ω : LowerPos n → ℤ) (Ba Bt : ℤ) :
    Fin (Fintype.card (LPRow V)) → ℤ :=
  fun i => lpRhs V Ω Ba Bt ((Fintype.equivFin (LPRow V)).symm i)

/-- **The feasible region of the program.** -/
noncomputable def lpPoly (V : Finset (Pt n d)) (Ω : LowerPos n → ℤ) (Ba Bt : ℤ) :
    Set (Fin (d + 1) → ℝ) :=
  polyhedron (lpC V) (lpB V Ω Ba Bt)

/-- The value `ka − χΩ` of a point at the costs `a` (the first `d` coordinates of `x`). -/
noncomputable def vtxVal (Ω : LowerPos n → ℤ) (p : Pt n d) (x : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, (p.1 i : ℝ) * x i.castSucc - ∑ e, (p.2 e : ℝ) * (Ω e : ℝ)

variable {V : Finset (Pt n d)} {Ω : LowerPos n → ℤ} {Ba Bt : ℤ}

/-- The row of a point. -/
theorem lpRow_inl_dot (p : V) (x : Fin (d + 1) → ℝ) :
    (fun j => (lpRow V (.inl p) j : ℝ)) ⬝ᵥ x =
      x (Fin.last d) - ∑ i, (p.1.1 i : ℝ) * x i.castSucc := by
  simp only [dotProduct, Fin.sum_univ_castSucc, lpRow, Fin.lastCases_last, Fin.lastCases_castSucc]
  push_cast
  simp only [neg_mul, sum_neg_distrib]
  ring

/-- The row of a side of the box. -/
theorem lpRow_inr_dot (s : Bool) (k : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
    (fun j => (lpRow V (.inr (s, k)) j : ℝ)) ⬝ᵥ x = if s then x k else -x k := by
  simp only [dotProduct, lpRow]
  rw [sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  cases s <;> simp

/-- Membership in a polyhedron given by rows indexed by a finite type. -/
theorem mem_polyhedron_iff_rows {ι : Type*} [Fintype ι] (r : ι → Fin (d + 1) → ℤ) (c : ι → ℤ)
    (x : Fin (d + 1) → ℝ) :
    x ∈ polyhedron (fun i => r ((Fintype.equivFin ι).symm i))
        (fun i => c ((Fintype.equivFin ι).symm i)) ↔
      ∀ k, (fun j => (r k j : ℝ)) ⬝ᵥ x ≤ c k := by
  refine ⟨fun h k => ?_, fun h i => h _⟩
  have := h (Fintype.equivFin ι k)
  unfold Ellipsoid.row at this
  simpa only [Equiv.symm_apply_apply] using this

/-- **The rows of the program** as inequalities. -/
theorem mem_lpPoly_iff (x : Fin (d + 1) → ℝ) :
    x ∈ lpPoly V Ω Ba Bt ↔ (∀ p ∈ V, x (Fin.last d) ≤ vtxVal Ω p x) ∧
      ∀ j, |x j| ≤ lpBox d Ba Bt j := by
  rw [lpPoly]; unfold lpC lpB; rw [mem_polyhedron_iff_rows]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun j => abs_le.2 ⟨?_, ?_⟩⟩
    · have := h (.inl ⟨p, hp⟩)
      rw [lpRow_inl_dot] at this
      simp only [lpRhs] at this
      push_cast at this
      rw [vtxVal]; linarith
    · have := h (.inr (false, j))
      rw [lpRow_inr_dot] at this
      simp only [lpRhs, Bool.false_eq_true, ↓reduceIte] at this
      linarith
    · have := h (.inr (true, j))
      rw [lpRow_inr_dot] at this
      simpa [lpRhs] using this
  · rintro ⟨h1, h2⟩ (⟨p, hp⟩ | ⟨s, k⟩)
    · rw [lpRow_inl_dot]
      simp only [lpRhs]
      have := h1 p hp
      rw [vtxVal] at this
      push_cast
      linarith
    · rw [lpRow_inr_dot]
      simp only [lpRhs]
      have := abs_le.1 (h2 k)
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte]; linarith

end Counting
