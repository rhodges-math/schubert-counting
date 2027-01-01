module

public import SchubertCounting.SkewFields.TightValue
public import Mathlib.Data.Int.Interval

/-! # Primary coefficients of products and the leveled matrix

For series above given values, the coefficient of a product at a primary value is a finite sum
of products of coefficients (`SkewFields.valPart_mul_eq_sum`).

For a potential `P` on states and levels `0, …, L`, the *leveled matrix* of a square `X` over
`k((F))` has entry at `((i, s), (j, t))` the coefficient of `Xᵢⱼ` at value `P j - P i + t - s`
(`SkewFields.lev`): it records the parts of `Xᵢⱼ` by loss `t - s`. For squares whose entries
`Xᵢⱼ` lie above `P j - P i` (`SkewFields.Above`), leveling is multiplicative
(`SkewFields.lev_mul`); it is additive and preserves the identity. Hence it carries the inverse
of `I - ∑_ℓ M_ℓ [ℓ]` to the inverse of the leveled square.
-/

@[expose] public section

namespace SkewFields

open MNSeries Matrix

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ}

/-- Coefficients of finite sums. -/
theorem coeff_finset_sum {β : Type*} (s : Finset β) (F : β → SeriesField k ι a)
    (g : CostGroup ι a) : (∑ e ∈ s, F e).coeff g = ∑ e ∈ s, (F e).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]

/-- The coefficient at value `d` is homogeneous of value `d`. -/
theorem isHomog_valPart (d : ℤ) (f : SeriesField k ι a) : IsHomog d (valPart a d f) :=
  fun g hg => by
    rw [coeff_valPart] at hg
    by_contra h
    exact hg (ite_eq_right_iff.2 fun h' => absurd h' h)

/-- The identity is homogeneous of value `0`. -/
theorem isHomog_one : IsHomog 0 (1 : SeriesField k ι a) := fun g hg => by
  rw [coeff_one] at hg
  by_cases h : g = 1
  · rw [h, cval_one]
  · exact absurd (ite_eq_right_iff.2 fun h' => absurd h' h) hg

/-- Differences of series above `c` lie above `c`. -/
theorem IsAbove.sub {c : ℤ} {f g : SeriesField k ι a} (hf : IsAbove c f) (hg : IsAbove c g) :
    IsAbove c (f - g) := fun x hx => by
  rw [coeff_sub] at hx
  by_cases h : f.coeff x = 0
  · rw [h, zero_sub] at hx; exact hg x (neg_ne_zero.1 hx)
  · exact hf x h

/-- Removing the coefficients at values `c, …, N` from a series above `c` leaves a series above
`N + 1`. -/
theorem isAbove_sub_sum {c : ℤ} {x : SeriesField k ι a} (hx : IsAbove c x) (N : ℤ) :
    IsAbove (N + 1) (x - ∑ e ∈ Finset.Icc c N, valPart a e x) := fun g hg => by
  rw [coeff_sub, coeff_finset_sum] at hg
  simp only [coeff_valPart, Finset.sum_ite_eq] at hg
  have hx0 : x.coeff g ≠ 0 := fun h0 => hg (by simp [h0])
  have h1 := hx g hx0
  by_contra hlt
  have hm : cval a g ∈ Finset.Icc c N := Finset.mem_Icc.2 ⟨h1, by omega⟩
  simp [hm] at hg

/-- The coefficient of a product at value `D`, for factors above `c` and `c'`. -/
theorem valPart_mul_Icc {c c' : ℤ} {x y : SeriesField k ι a} (hx : IsAbove c x)
    (hy : IsAbove c' y) (D : ℤ) :
    valPart a D (x * y) = ∑ e ∈ Finset.Icc c (D - c'), valPart a e x * valPart a (D - e) y := by
  set r := x - ∑ e ∈ Finset.Icc c (D - c'), valPart a e x
  have hr : IsAbove (D - c' + 1) r := isAbove_sub_sum hx _
  have hxr : x = ∑ e ∈ Finset.Icc c (D - c'), valPart a e x + r := by
    simp only [r, add_sub_cancel]
  have h0 : valPart a D (r * y) = 0 := valPart_eq_zero_of_isAbove (hr.mul hy) (by omega)
  conv_lhs => rw [hxr]
  rw [add_mul, map_add, h0, add_zero, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun e _ => valPart_mul_left D (isHomog_valPart e x) y

/-- The coefficient of a product at value `D`, for factors above `c` and `c'`, as a sum over any
set of values containing `c, …, D - c'`. -/
theorem valPart_mul_eq_sum {c c' : ℤ} {x y : SeriesField k ι a} (hx : IsAbove c x)
    (hy : IsAbove c' y) (D : ℤ) (S : Finset ℤ) (hS : ∀ e, c ≤ e → e ≤ D - c' → e ∈ S) :
    valPart a D (x * y) = ∑ e ∈ S, valPart a e x * valPart a (D - e) y := by
  rw [valPart_mul_Icc hx hy]
  refine Finset.sum_subset (fun e he => ?_) fun e _ he => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 he
    exact hS e h1 h2
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at he
    rcases he with he | he
    · rw [valPart_eq_zero_of_isAbove hx he, zero_mul]
    · rw [valPart_eq_zero_of_isAbove hy (by omega : D - e < c'), mul_zero]

/-! ### The leveled matrix -/

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The entries `Xᵢⱼ` lie above `P j - P i`. -/
def Above (P : σ → ℤ) (X : Matrix σ σ (SeriesField k ι a)) : Prop :=
  ∀ i j, IsAbove (P j - P i) (X i j)

/-- The leveled matrix: the entry at `((i, s), (j, t))` is the coefficient of `Xᵢⱼ` at value
`P j - P i + t - s`. -/
def lev (P : σ → ℤ) (L : ℕ) (X : Matrix σ σ (SeriesField k ι a)) :
    Matrix (σ × Fin (L + 1)) (σ × Fin (L + 1)) (SeriesField k ι a) :=
  fun x y => valPart a (P y.1 - P x.1 + ((y.2 : ℕ) : ℤ) - ((x.2 : ℕ) : ℤ)) (X x.1 y.1)

omit [Fintype σ] [DecidableEq σ] in
/-- Leveling is additive. -/
theorem lev_sub (P : σ → ℤ) (L : ℕ) (X Y : Matrix σ σ (SeriesField k ι a)) :
    lev P L (X - Y) = lev P L X - lev P L Y := by
  funext x y
  exact map_sub (valPart (k := k) a _) _ _

omit [Fintype σ] in
/-- The leveled identity is the identity. -/
theorem lev_one (P : σ → ℤ) (L : ℕ) : lev P L (1 : Matrix σ σ (SeriesField k ι a)) = 1 := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [lev, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    have e : ((0 : ℤ) = P i - P i + ((t : ℕ) : ℤ) - ((s : ℕ) : ℤ)) ↔ s = t := by
      constructor
      · intro h; ext; omega
      · rintro rfl; ring
    simp only [↓reduceIte, true_and, valPart_of_isHomog isHomog_one, e]
  · simp [hij]

omit [DecidableEq σ] in
/-- Leveling is multiplicative on squares above the potential. -/
theorem lev_mul {P : σ → ℤ} {X Y : Matrix σ σ (SeriesField k ι a)} (hX : Above P X)
    (hY : Above P Y) (L : ℕ) : lev P L (X * Y) = lev P L X * lev P L Y := by
  refine Matrix.ext fun ⟨i, s⟩ ⟨j, t⟩ => ?_
  simp only [lev, Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  set f : Fin (L + 1) → ℤ := fun u => P l - P i + ((u : ℕ) : ℤ) - ((s : ℕ) : ℤ)
  have hf : Function.Injective f := fun u v h => by
    ext
    simp only [f] at h
    omega
  rw [valPart_mul_eq_sum (hX i l) (hY l j) _ (Finset.univ.image f), Finset.sum_image
    fun u _ v _ h => hf h]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have e : P j - P i + ((t : ℕ) : ℤ) - ((s : ℕ) : ℤ) - f u =
        P j - P l + ((t : ℕ) : ℤ) - ((u : ℕ) : ℤ) := by
      simp only [f]; ring
    rw [e]
  · intro e h1 h2
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = e - (P l - P i) + ((s : ℕ) : ℤ) :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have ht := t.2
    refine Finset.mem_image.2 ⟨⟨u, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [f]
    omega

end SkewFields
