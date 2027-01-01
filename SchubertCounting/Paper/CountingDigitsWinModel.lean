module

public import SchubertCounting.Paper.CountingOptimizerSpan

/-!
# The window `E_l = π^{-l}𝒪^s / π^l𝒪^s`

For a division ring `D` and `l ≥ 0`, the quotient `E_l` is modelled by the coefficients of the
degrees `-l, …, l-1` of the `s` coordinates: `Win D s l = Fin s × Fin (2l) → D`, a right
`D`-space (a module over `Dᵐᵒᵖ`), of dimension `2ls`. The image of a column `x ∈ π^{-l}𝒪^s` is
`winVec l x`, the coefficients `0, …, 2l-1` of `π^l x` (RANK's `truncVec`). Then

* multiplication by `π` induces the nilpotent shift `truncMat (2l) (π I)` (`winVec_mulVec`);
* an integral `F` induces `F̂ = truncMat (2l) F`: in order of increasing degree, its block in
  position `(i, j)` is `[π^{i-j}] F` for `i ≥ j` and zero otherwise (`winVec_mulVec`);
* `winVec` is additive and right `D`-linear (`winVec_rMul_C`), and its kernel on `π^{-l}𝒪^s` is
  `π^l𝒪^s` (`winVec_eq_iff`).

`IsWin l V`: `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s` (the specified range).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- The window space `E_l`: coefficients of the degrees `-l, …, l-1` of `s` coordinates. -/
abbrev Win (D : Type*) (s l : ℕ) : Type _ := Fin s × Fin (2 * l) → D

/-- **The image of a column in `E_l`**: the coefficients `0, …, 2l-1` of `π^l x`. -/
noncomputable def winVec (l : ℕ) (x : Fin s → Laur D) : Win D s l :=
  truncVec (2 * l) fun i => piPow l * x i

/-- `π^j 𝒪^s` as a lattice. -/
noncomputable def piLat (s : ℕ) (j : ℤ) : Set (Fin s → Laur D) :=
  latOf (diagonal fun _ : Fin s => (piPow j : Laur D))

/-- A pair member **in the specified range**: `π^l𝒪^s ⊆ V ⊆ π^{-l}𝒪^s`. -/
def IsWin (l : ℕ) (V : Set (Fin s → Laur D)) : Prop :=
  piLat s l ⊆ V ∧ V ⊆ piLat s (-l)

/-- The coefficients of `winVec`. -/
theorem winVec_apply (l : ℕ) (x : Fin s → Laur D) (p : Fin s × Fin (2 * l)) :
    winVec l x p = coeffL (x p.1) ((p.2 : ℤ) - l) := by
  rw [winVec, truncVec, coeffL_piPow_mul]

/-- `x ∈ π^j 𝒪^s` iff all coefficients of degree `< j` vanish. -/
theorem mem_piLat {j : ℤ} {x : Fin s → Laur D} :
    x ∈ piLat s j ↔ ∀ i, ∀ t < j, coeffL (x i) t = 0 := by
  constructor
  · rintro ⟨v, hv, rfl⟩ i t ht
    rw [mulVec_diagonal, coeffL_piPow_mul]
    exact hv i _ (by omega)
  · intro h
    refine ⟨fun i => piPow (-j) * x i, fun i t ht => ?_, ?_⟩
    · rw [coeffL_piPow_mul]; exact h i _ (by omega)
    · funext i
      rw [mulVec_diagonal, ← mul_assoc, piPow_mul, add_neg_cancel, piPow_zero, one_mul]

/-- `x ∈ π^j 𝒪^s` iff `π^{-j} x` is integral. -/
theorem mem_piLat_iff_int {j : ℤ} {x : Fin s → Laur D} :
    x ∈ piLat s j ↔ ∀ i, IsIntL (piPow (-j) * x i) := by
  rw [mem_piLat]
  refine ⟨fun h i t ht => ?_, fun h i t ht => ?_⟩
  · rw [coeffL_piPow_mul]; exact h i _ (by omega)
  · have := h i (t - j) (by omega)
    rwa [coeffL_piPow_mul, sub_neg_eq_add, sub_add_cancel] at this

/-- `winVec` is additive. -/
theorem winVec_add (l : ℕ) (x y : Fin s → Laur D) :
    winVec l (x + y) = winVec l x + winVec l y := by
  ext p; simp only [winVec_apply, Pi.add_apply, coeffL_add]

/-- `winVec` of `0`. -/
theorem winVec_zero (l : ℕ) : winVec l (0 : Fin s → Laur D) = 0 := by
  ext p; simp only [winVec_apply, Pi.zero_apply, coeffL_zero]

/-- `winVec` of a difference. -/
theorem winVec_sub (l : ℕ) (x y : Fin s → Laur D) :
    winVec l (x - y) = winVec l x - winVec l y := by
  ext p; simp only [winVec_apply, Pi.sub_apply, coeffL_sub]

/-- `winVec` is right `D`-linear: `winVec (x c) = winVec x · c` for constants `c ∈ D`. -/
theorem winVec_rMul_C (l : ℕ) (x : Fin s → Laur D) (c : D) :
    winVec l (rMul x (MNSeries.C c)) = MulOpposite.op c • winVec l x := by
  ext p
  simp only [winVec_apply, rMul, coeffL_mul_C, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]

/-- **Kernel of `winVec`**: for `x, y ∈ π^{-l}𝒪^s`, `winVec x = winVec y` iff
`x - y ∈ π^l𝒪^s`. -/
theorem winVec_eq_iff {l : ℕ} {x y : Fin s → Laur D} (hx : x ∈ piLat s (-l))
    (hy : y ∈ piLat s (-l)) : winVec l x = winVec l y ↔ x - y ∈ piLat s l := by
  rw [mem_piLat] at hx hy ⊢
  constructor
  · intro h i t ht
    rw [Pi.sub_apply, coeffL_sub]
    by_cases ht' : t < -(l : ℤ)
    · rw [hx i t ht', hy i t ht', sub_zero]
    · have := congrFun h (i, ⟨(t + l).toNat, by omega⟩)
      rw [winVec_apply, winVec_apply] at this
      have e : (((t + l).toNat : ℕ) : ℤ) - l = t := by omega
      rw [e] at this
      rw [this, sub_self]
  · intro h
    ext p
    rw [winVec_apply, winVec_apply, ← sub_eq_zero, ← coeffL_sub]
    exact h p.1 _ (by have := p.2.2; omega)

/-- **Induced maps**: for an integral `A` and `x ∈ π^{-l}𝒪^s`,
`winVec (A x) = truncMat (2l) A · winVec x`. -/
theorem winVec_mulVec {l : ℕ} {A : Matrix (Fin s) (Fin s) (Laur D)} (hA : IsIntMat A)
    {x : Fin s → Laur D} (hx : x ∈ piLat s (-l)) :
    winVec l (A *ᵥ x) = truncMat (2 * l) A *ᵥ winVec l x := by
  rw [mem_piLat_iff_int, neg_neg] at hx
  have e : (fun i => (piPow l : Laur D) * (A *ᵥ x) i) = A *ᵥ fun i => piPow l * x i := by
    funext i
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun (j : Fin s) _ => ?_)
    rw [← mul_assoc, piPow_comm (l : ℤ) (A i j), mul_assoc]
  rw [winVec, e, truncVec_mulVec hA hx]; rfl

/-- Right multiplication commutes with integral matrices on the left. -/
theorem rMul_piPow (x : Fin s → Laur D) (j : ℤ) :
    rMul x (piPow j) = (diagonal fun _ => (piPow j : Laur D)) *ᵥ x := by
  funext i; rw [mulVec_diagonal, rMul, piPow_comm]

end Counting
