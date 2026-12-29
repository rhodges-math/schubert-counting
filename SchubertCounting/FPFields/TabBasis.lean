import SchubertCounting.FPLinearAlgebra.ExtField
import Mathlib.Algebra.Algebra.Equiv

/-!
# Structure constants of an algebra with a basis

Let `R` be a commutative algebra over `F₀` with a basis `b` indexed by `Fin N`. Its
**structure constants** (`FPFields.tabOf`) are the coordinates of the products of basis vectors.
The coordinates of a product are given by them (`FPFields.crd_mul_tab`), and two algebras with
bases having the same structure constants and with `1` as basis vector `0` are isomorphic by the
map preserving coordinates (`FPFields.tabEquiv`).
-/

namespace FPFields

open FPLinearAlgebra Finset

variable {F₀ R R' : Type*} [CommRing F₀] [CommRing R] [Algebra F₀ R] [CommRing R'] [Algebra F₀ R']
  {N : ℕ}

/-- Basis vector `i` (`0` for `i ≥ N`). -/
noncomputable def bv (b : Module.Basis (Fin N) F₀ R) (i : ℕ) : R :=
  if h : i < N then b ⟨i, h⟩ else 0

/-- **The structure constants**: coordinate `k` of the product of basis vectors `i` and `j`. -/
noncomputable def tabOf (b : Module.Basis (Fin N) F₀ R) (i j k : ℕ) : F₀ :=
  crd b (bv b i * bv b j) k

variable (b : Module.Basis (Fin N) F₀ R)

/-- Every element is the combination of its coordinates. -/
theorem eq_sum_crd (x : R) : x = ∑ i ∈ range N, crd b x i • bv b i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => crd b x i • bv b i) N]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [crd, bv, dite_eq_left i.isLt]

/-- Coordinates of a basis vector. -/
theorem crd_bv {i : ℕ} (hi : i < N) (k : ℕ) : crd b (bv b i) k = if k = i then 1 else 0 := by
  unfold crd bv
  rw [dite_eq_left hi]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hki : k = i
    · subst hki; simp
    · rw [ite_eq_right (fun h => hki (congrArg Fin.val h).symm), ite_eq_right hki]
  · rw [dite_eq_right hk, ite_eq_right (by omega)]

/-- Elements with the same coordinates are equal. -/
theorem eq_of_crd {x y : R} (h : ∀ k < N, crd b x k = crd b y k) : x = y := by
  rw [eq_sum_crd b x, eq_sum_crd b y]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- Coordinates of a combination of basis vectors. -/
theorem crd_sum_smul (x : ℕ → F₀) {k : ℕ} (hk : k < N) :
    crd b (∑ i ∈ range N, x i • bv b i) k = x k := by
  rw [crd_sum, Finset.sum_eq_single k]
  · rw [crd_smul, crd_bv b hk, ite_eq_left rfl, mul_one]
  · intro i hi hik
    rw [crd_smul, crd_bv b (Finset.mem_range.mp hi), ite_eq_right (Ne.symm hik), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

/-- **The coordinates of a product** through the structure constants. -/
theorem crd_mul_tab (x y : R) (k : ℕ) :
    crd b (x * y) k = ∑ i ∈ range N, ∑ j ∈ range N, crd b x i * crd b y j * tabOf b i j k := by
  conv_lhs => rw [eq_sum_crd b x, eq_sum_crd b y]
  rw [Finset.sum_mul_sum, crd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, crd_smul, tabOf]

/-- The coordinates of a product with a basis vector. -/
theorem crd_mul_bv (x : R) {j : ℕ} (hj : j < N) (k : ℕ) :
    crd b (x * bv b j) k = ∑ i ∈ range N, crd b x i * tabOf b i j k := by
  rw [crd_mul_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [crd_bv b hj, ite_eq_left rfl, mul_one]
  · intro l _ hl
    rw [crd_bv b hj, ite_eq_right hl, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- The coordinates of `1` when `1` is basis vector `0`. -/
theorem crd_one_of (hN : 0 < N) (h1 : bv b 0 = 1) (k : ℕ) :
    crd b (1 : R) k = if k = 0 then 1 else 0 := by
  rw [← h1, crd_bv b hN]

/-- **A solution of the system of multiplication by `a` with right side the coordinates of `1`
gives an inverse of `a`.** -/
theorem mul_sum_eq_one (hN : 0 < N) (h1 : bv b 0 = 1) (a : R) {x : ℕ → F₀}
    (hx : ∀ l < N, ∑ j ∈ range N, crd b (a * bv b j) l * x j = if l = 0 then 1 else 0) :
    a * ∑ j ∈ range N, x j • bv b j = 1 := by
  refine eq_of_crd b fun l hl => ?_
  rw [crd_one_of b hN h1, ← hx l hl, Finset.mul_sum, crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, crd_smul, mul_comm]

/-- **The coordinates of an inverse solve the system** of multiplication. -/
theorem solves_inv (hN : 0 < N) (h1 : bv b 0 = 1) {a c : R} (hac : a * c = 1) :
    ∀ l < N, ∑ j ∈ range N, crd b (a * bv b j) l * crd b c j = if l = 0 then 1 else 0 := by
  intro l _
  rw [← crd_one_of b hN h1, ← hac]
  conv_rhs => rw [eq_sum_crd b c]
  rw [Finset.mul_sum, crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, crd_smul, mul_comm]

/-- The linear map preserving coordinates. -/
noncomputable def crdEquiv (b : Module.Basis (Fin N) F₀ R) (b' : Module.Basis (Fin N) F₀ R') :
    R ≃ₗ[F₀] R' :=
  b.repr.trans b'.repr.symm

variable (b' : Module.Basis (Fin N) F₀ R')

/-- The map preserving coordinates preserves coordinates. -/
theorem crd_crdEquiv (x : R) (k : ℕ) : crd b' (crdEquiv b b' x) k = crd b x k := by
  unfold crd crdEquiv
  split_ifs
  · simp
  · rfl

/-- The map preserving coordinates sends basis vectors to basis vectors. -/
theorem crdEquiv_bv (i : ℕ) : crdEquiv b b' (bv b i) = bv b' i := by
  unfold bv crdEquiv
  split_ifs
  · simp
  · simp

/-- **Bases with the same structure constants**, both with `1` as basis vector `0`, give an
isomorphism of algebras preserving coordinates. -/
noncomputable def tabEquiv (h1 : bv b 0 = 1) (h1' : bv b' 0 = 1)
    (ht : ∀ i < N, ∀ j < N, ∀ k < N, tabOf b i j k = tabOf b' i j k) : R ≃ₐ[F₀] R' :=
  AlgEquiv.ofLinearEquiv (crdEquiv b b') (by rw [← h1, crdEquiv_bv b b' 0, h1'])
    fun x y => eq_of_crd b' fun k hk => by
      rw [crd_crdEquiv, crd_mul_tab, crd_mul_tab]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [crd_crdEquiv, crd_crdEquiv,
        ht i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) k hk]

/-- `FPFields.tabEquiv` preserves coordinates. -/
theorem crd_tabEquiv (h1 : bv b 0 = 1) (h1' : bv b' 0 = 1)
    (ht : ∀ i < N, ∀ j < N, ∀ k < N, tabOf b i j k = tabOf b' i j k) (x : R) (k : ℕ) :
    crd b' (tabEquiv b b' h1 h1' ht x) k = crd b x k :=
  crd_crdEquiv b b' x k

end FPFields
