module

public import SchubertCounting.Ellipsoid.Rounding
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Vertices of rational polyhedra are small

Let `P = {x ∈ ℝ^d | C x ≤ b}` for an integer system with `m` rows and entries at most `U`
(`Ellipsoid.polyhedron`). Every extreme point `x` of `P` is a small rational point: `x = N/D`
with integers `0 < D ≤ H` and `|Nⱼ| ≤ H`, where `H = (d m U²)^d` (`Ellipsoid.isSmall_of_extreme`).

Proof (the basic-solution argument, compare Schrijver, *Theory of Linear and Integer
Programming*, §8.5 and §10.2): if a direction `e ≠ 0` were orthogonal to all rows tight at `x`,
then `x ± δ e ∈ P` for small `δ > 0`, and `x` would not be extreme. Hence the Gram matrix
`G = Σ_{tight} rᵢ rᵢᵀ` of the tight rows is invertible, and `G x = Σ_{tight} bᵢ rᵢ`. By Cramer's
rule `det G · x` is the integer vector of the determinants of `G` with a column replaced, and
Hadamard's bound gives `|det| ≤ (d m U²)^d` for all of them.

## Main definitions

* `Ellipsoid.polyhedron C b`: the polyhedron `{x | C x ≤ b}`.
* `Ellipsoid.IsSmall H x`: `x = N/D` with integers `0 < D ≤ H`, `|Nⱼ| ≤ H`.
* `Ellipsoid.vertexBound d m U`: the bound `(d m U²)^d`.

## Main results

* `Ellipsoid.isSmall_of_extreme`: extreme points are small.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d m : ℕ}

/-- Row `i` of an integer matrix, as a real vector. -/
def row (C : Fin m → Fin d → ℤ) (i : Fin m) : Fin d → ℝ := fun j => (C i j : ℝ)

/-- The polyhedron `{x ∈ ℝ^d | C x ≤ b}` of an integer system. -/
def polyhedron (C : Fin m → Fin d → ℤ) (b : Fin m → ℤ) : Set (Fin d → ℝ) :=
  {x | ∀ i, row C i ⬝ᵥ x ≤ b i}

/-- `x = N/D` with integers `0 < D ≤ H` and `|Nⱼ| ≤ H`. -/
def IsSmall (H : ℕ) (x : Fin d → ℝ) : Prop :=
  ∃ D : ℤ, 0 < D ∧ D ≤ H ∧ ∃ N : Fin d → ℤ, (∀ j, |N j| ≤ H) ∧ ∀ j, x j = N j / D

/-- The bound `(d m U²)^d` on the numerators and denominators of vertices. -/
def vertexBound (d m U : ℕ) : ℕ := (d * (m * U ^ 2)) ^ d

/-- Polyhedra are convex. -/
theorem convex_polyhedron (C : Fin m → Fin d → ℤ) (b : Fin m → ℤ) :
    Convex ℝ (polyhedron C b) := by
  intro x hx y hy s t hs ht hst i
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 := mul_le_mul_of_nonneg_left (hy i) ht
  have h3 : s * (b i : ℝ) + t * b i = b i := by rw [← add_mul, hst, one_mul]
  linarith

/-- The coordinates of a small point are at most `H` in absolute value. -/
theorem IsSmall.abs_le {H : ℕ} {x : Fin d → ℝ} (hx : IsSmall H x) (j : Fin d) : |x j| ≤ H := by
  obtain ⟨D, hD, -, N, hN, hx⟩ := hx
  rw [hx j, abs_div]
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [abs_of_pos (by linarith : (0 : ℝ) < D), div_le_iff₀ (by linarith)]
  have : |(N j : ℝ)| ≤ H := by exact_mod_cast hN j
  nlinarith [abs_nonneg (N j : ℝ)]

/-- A point that is small for `H` is small for every larger bound. -/
theorem IsSmall.mono {H H' : ℕ} {x : Fin d → ℝ} (hx : IsSmall H x) (hH : H ≤ H') :
    IsSmall H' x := by
  obtain ⟨D, hD, hDH, N, hN, hx⟩ := hx
  have hH' : (H : ℤ) ≤ H' := by exact_mod_cast hH
  exact ⟨D, hD, hDH.trans hH', N, fun j => (hN j).trans hH', hx⟩

/-- At an extreme point, no nonzero direction is orthogonal to all tight rows. -/
theorem eq_zero_of_tight {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ (polyhedron C b).extremePoints ℝ) {e : Fin d → ℝ}
    (he : ∀ i, row C i ⬝ᵥ x = b i → row C i ⬝ᵥ e = 0) : e = 0 := by
  have hxP := hx.1
  set sl : Fin m → ℝ := fun i => if row C i ⬝ᵥ x = b i then 1 else b i - row C i ⬝ᵥ x
  have hsl : ∀ i, 0 < sl i := fun i => by
    simp only [sl]; split_ifs with h
    · exact one_pos
    · exact sub_pos.mpr (lt_of_le_of_ne (hxP i) h)
  set S := ∑ i, |row C i ⬝ᵥ e| / sl i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hsl i).le
  set δ := 1 / (1 + S)
  have hδ : 0 < δ := by positivity
  have hmove : ∀ σ : ℝ, |σ| ≤ 1 → x + (σ * δ) • e ∈ polyhedron C b := by
    intro σ hσ i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases ht : row C i ⬝ᵥ x = b i
    · rw [he i ht, mul_zero, add_zero]; exact hxP i
    · have hsli : sl i = b i - row C i ⬝ᵥ x := by simp [sl, ht]
      have h1 : |row C i ⬝ᵥ e| / sl i ≤ S :=
        Finset.single_le_sum (f := fun i => |row C i ⬝ᵥ e| / sl i)
          (fun i _ => div_nonneg (abs_nonneg _) (hsl i).le) (Finset.mem_univ i)
      have h2 : δ * |row C i ⬝ᵥ e| ≤ sl i := by
        rw [div_le_iff₀ (hsl i)] at h1
        have : δ * (1 + S) = 1 := by
          have : (1 + S) ≠ 0 := by positivity
          simp only [δ]; field_simp
        nlinarith [abs_nonneg (row C i ⬝ᵥ e), hsl i]
      have h3 : σ * δ * (row C i ⬝ᵥ e) ≤ δ * |row C i ⬝ᵥ e| := by
        have := abs_mul (σ * δ) (row C i ⬝ᵥ e)
        have h4 : |σ * δ| ≤ δ := by
          rw [abs_mul, abs_of_pos hδ]; nlinarith [abs_nonneg σ]
        calc σ * δ * (row C i ⬝ᵥ e) ≤ |σ * δ * (row C i ⬝ᵥ e)| := le_abs_self _
          _ = |σ * δ| * |row C i ⬝ᵥ e| := abs_mul _ _
          _ ≤ δ * |row C i ⬝ᵥ e| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      linarith
  have hp := hmove 1 (by norm_num)
  have hm := hmove (-1) (by norm_num)
  have hseg : x ∈ openSegment ℝ (x + ((-1) * δ) • e) (x + (1 * δ) • e) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have := ((mem_extremePoints.mp hx).2 _ hm _ hp hseg).2
  have h0 : (1 * δ) • e = 0 := by
    have := congrArg (fun y => y - x) this
    simpa using this
  rcases smul_eq_zero.mp h0 with h | h
  · exact absurd h (by positivity)
  · exact h

/-- **Extreme points are small.** For an integer system with `m` rows and entries at most `U`,
every extreme point of `{x | C x ≤ b}` is `N/D` with `0 < D ≤ (d m U²)^d` and
`|Nⱼ| ≤ (d m U²)^d`. -/
theorem isSmall_of_extreme {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ} {U : ℕ}
    (hC : ∀ i j, |C i j| ≤ U) (hb : ∀ i, |b i| ≤ U) {x : Fin d → ℝ}
    (hx : x ∈ (polyhedron C b).extremePoints ℝ) : IsSmall (vertexBound d m U) x := by
  classical
  set T := Finset.univ.filter fun i => row C i ⬝ᵥ x = b i
  set G : Matrix (Fin d) (Fin d) ℤ := ∑ i ∈ T, vecMulVec (C i) (C i)
  set h : Fin d → ℤ := ∑ i ∈ T, b i • C i
  set Gr : Matrix (Fin d) (Fin d) ℝ := G.map (Int.castRingHom ℝ)
  set hr : Fin d → ℝ := fun j => (h j : ℝ)
  have hGr : ∀ v, Gr *ᵥ v = ∑ i ∈ T, (row C i ⬝ᵥ v) • row C i := by
    intro v; ext k
    simp only [Gr, G, Matrix.map_apply, mulVec, dotProduct, Finset.sum_apply, row,
      Matrix.sum_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hGx : Gr *ᵥ x = hr := by
    rw [hGr]; ext k
    simp only [hr, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hinj : Function.Injective Gr.mulVec := by
    intro v w hvw
    have h0 : Gr *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
    have hq : (v - w) ⬝ᵥ (Gr *ᵥ (v - w)) = ∑ i ∈ T, (row C i ⬝ᵥ (v - w)) ^ 2 := by
      rw [hGr, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]
    rw [h0, dotProduct_zero] at hq
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hq.symm
    have := eq_zero_of_tight hx (e := v - w) (fun i hi => by
      have := hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    exact sub_eq_zero.mp this
  have hU : IsUnit Gr := mulVec_injective_iff_isUnit.mp hinj
  have hdetr : Gr.det = (G.det : ℝ) := (RingHom.map_det _ _).symm
  have hdet0 : G.det ≠ 0 := by
    intro h0
    have := (isUnit_iff_isUnit_det Gr).mp hU
    rw [hdetr, h0, Int.cast_zero] at this
    exact not_isUnit_zero this
  have hcr : cramer Gr hr = Gr.det • x := by
    apply hinj
    rw [mulVec_cramer, mulVec_smul, hGx]
  -- entry bounds
  have hGb : ∀ j k, |G j k| ≤ (m * U ^ 2 : ℕ) := by
    intro j k
    simp only [G, Matrix.sum_apply, vecMulVec_apply]
    calc |∑ i ∈ T, C i j * C i k| ≤ ∑ i ∈ T, |C i j * C i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T, ((U : ℤ) * U) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul (hC i j) (hC i k) (abs_nonneg _) (by positivity)
      _ ≤ ∑ _i : Fin m, ((U : ℤ) * U) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = (m * U ^ 2 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hhb : ∀ j, |h j| ≤ (m * U ^ 2 : ℕ) := by
    intro j
    simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc |∑ i ∈ T, b i * C i j| ≤ ∑ i ∈ T, |b i * C i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T, ((U : ℤ) * U) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul (hb i) (hC i j) (abs_nonneg _) (by positivity)
      _ ≤ ∑ _i : Fin m, ((U : ℤ) * U) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = (m * U ^ 2 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hbound : ∀ A : Matrix (Fin d) (Fin d) ℤ, (∀ j k, |A j k| ≤ (m * U ^ 2 : ℕ)) →
      |A.det| ≤ vertexBound d m U := by
    intro A hA
    have := LinearProgramming.abs_int_det_le_pow A _ (by positivity) hA
    simpa [vertexBound] using this
  have hupd : ∀ j, ∀ r k, |(G.updateCol j h) r k| ≤ (m * U ^ 2 : ℕ) := by
    intro j r k
    simp only [updateCol_apply]
    split_ifs
    · exact hhb r
    · exact hGb r k
  set σ : ℤ := if 0 < G.det then 1 else -1 with hσ
  have hσabs : |σ| = 1 := by simp only [hσ]; split_ifs <;> simp
  refine ⟨|G.det|, abs_pos.mpr hdet0, hbound G hGb,
    fun j => σ * (G.updateCol j h).det, fun j => ?_, fun j => ?_⟩
  · rw [abs_mul, hσabs, one_mul]; exact hbound _ (hupd j)
  · have hj := congrFun hcr j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul, hdetr] at hj
    have hmap : Gr.updateCol j hr = (G.updateCol j h).map (Int.castRingHom ℝ) := by
      ext r k
      simp only [Gr, hr, updateCol_apply, Matrix.map_apply]
      split_ifs <;> rfl
    have hupdr : (Gr.updateCol j hr).det = ((G.updateCol j h).det : ℝ) := by
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [hupdr] at hj
    have hd0 : (G.det : ℝ) ≠ 0 := by exact_mod_cast hdet0
    rcases lt_or_gt_of_ne hdet0 with hneg | hpos
    · have : σ = -1 := by simp [hσ, not_lt.mpr hneg.le]
      rw [this, abs_of_neg hneg, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_neg, hj]
      field_simp
    · have : σ = 1 := by simp [hσ, hpos]
      rw [this, abs_of_pos hpos, Int.cast_mul, Int.cast_one, one_mul, hj]
      field_simp

end Ellipsoid
