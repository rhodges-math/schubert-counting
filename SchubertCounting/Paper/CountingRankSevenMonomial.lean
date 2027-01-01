module

public import SchubertCounting.Paper.CountingIncidenceRealize

/-!
# Shear products conjugated by diagonal matrices

If the parameter of every recorded shear `I + E_{rc}(x)` is a ratio `μ_r / μ_c` of nonzero
scalars, the shear product is the conjugate of the product at parameter one by the diagonal
matrix `diag(μ)`. Hence every entry of the matrix `M(q)` of §2.3 is an integer times a ratio of
the scalars `μ`. This is the monomial form of the incidence matrix used in Remark 5.26: the
roots of each chart form a forest, and `μ` is given by the potentials of that forest.

* `prod_shear_conj`: the conjugation identity for a list of recorded shears.
* `prod_shear_eq_foldr`: a shear product is computed by successive row additions.
* `paramMatrix_eq_conj`: the entries of `M(q)` in terms of the two products at parameter one.
-/

@[expose] public section

namespace Counting.RankSeven

open Matrix

variable {n : ℕ}

section Field

variable {K : Type*} [Field K]

/-- Conjugating a matrix unit by `diag(μ)` multiplies it by `μ_r / μ_c`. -/
theorem diagonal_conj_single (μ : Fin n → K) (r c : Fin n) (t : K) :
    diagonal μ * single r c t * diagonal (fun i => (μ i)⁻¹) = single r c (μ r * t * (μ c)⁻¹) := by
  ext i j
  simp only [mul_diagonal, diagonal_mul, single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    ring
  · simp

/-- Conjugating the identity by an invertible diagonal matrix gives the identity. -/
theorem diagonal_conj_one (μ : Fin n → K) (hμ : ∀ i, μ i ≠ 0) :
    diagonal μ * 1 * diagonal (fun i => (μ i)⁻¹) = 1 := by
  rw [Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (hμ i)

/-- A shear whose parameter is `t μ_r / μ_c` is the conjugate of the shear with parameter `t`. -/
theorem shear_conj (μ : Fin n → K) (hμ : ∀ i, μ i ≠ 0) (r c : Fin n) (t x : K)
    (hx : x * μ c = μ r) :
    shear r c (t * x) = diagonal μ * shear r c t * diagonal (fun i => (μ i)⁻¹) := by
  rw [shear, shear, Matrix.mul_add, Matrix.add_mul, diagonal_conj_one μ hμ,
    diagonal_conj_single]
  congr 2
  rw [← hx, mul_comm (x * μ c) t, mul_assoc, mul_assoc, mul_inv_cancel₀ (hμ c), mul_one]

/-- **Diagonal conjugation of a shear product.** If each recorded shear `(r, c, k)` has
parameter `x_k` with `x_k μ_c = μ_r`, the product with parameters `t x_k` is the conjugate by
`diag(μ)` of the product with parameters `t`. -/
theorem prod_shear_conj (μ : Fin n → K) (hμ : ∀ i, μ i ≠ 0) (t : K) (x : ℕ → K)
    (l : List (Fin n × Fin n × ℕ)) (h : ∀ s ∈ l, x s.2.2 * μ s.2.1 = μ s.1) :
    (l.map fun s => shear s.1 s.2.1 (t * x s.2.2)).prod =
      diagonal μ * (l.map fun s => shear s.1 s.2.1 t).prod * diagonal (fun i => (μ i)⁻¹) := by
  induction l with
  | nil => exact (diagonal_conj_one μ hμ).symm
  | cons s l ih =>
    have hs := h s List.mem_cons_self
    have hl := ih fun s' hs' => h s' (List.mem_cons_of_mem s hs')
    have hinv : diagonal (fun i => (μ i)⁻¹) * diagonal μ = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hμ i)
    simp only [List.map_cons, List.prod_cons]
    rw [hl, shear_conj μ hμ s.1 s.2.1 t _ hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal fun i => (μ i)⁻¹) (diagonal μ), hinv, Matrix.one_mul]

end Field

section Ring

variable {R : Type*} [Ring R]

/-- One row addition: the product `(I + E_{rc}(t)) A`. -/
def rowAdd (s : Fin n × Fin n × ℕ) (t : R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => A i j + if i = s.1 then t * A s.2.1 j else 0

/-- Left multiplication by a shear is a row addition. -/
theorem shear_mul_eq_rowAdd (s : Fin n × Fin n × ℕ) (t : R) (A : Matrix (Fin n) (Fin n) R) :
    shear s.1 s.2.1 t * A = rowAdd s t A := by
  refine Matrix.ext fun i j => ?_
  have h : (shear s.1 s.2.1 t * A) i j = A i j + (single s.1 s.2.1 t * A) i j := by
    rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  rw [h]
  change _ = A i j + if i = s.1 then t * A s.2.1 j else 0
  by_cases hi : i = s.1
  · subst hi
    simp only [single_mul_apply_same, ite_true]
  · simp only [single_mul_apply_of_ne (h := hi), hi, ite_false]

/-- A shear product is computed by successive row additions. -/
theorem prod_shear_eq_foldr (t : R) (l : List (Fin n × Fin n × ℕ)) :
    (l.map fun s => shear s.1 s.2.1 t).prod = l.foldr (fun s A => rowAdd s t A) 1 := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.map_cons, List.prod_cons, ih, shear_mul_eq_rowAdd, List.foldr_cons]

end Ring

section Chart

variable {K : Type*} [Field K]

/-- The product `X(1)` of the first chart at parameter one. -/
def unitX (a z : Equiv.Perm (Fin n)) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  ((chartSteps a z).reverse.map fun s => shear s.1 s.2.1 (1 : R)).prod

/-- The inverse `Y(1)⁻¹` of the second chart at parameter one. -/
def unitYInv (a' z : Equiv.Perm (Fin n)) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  ((chartSteps a' z).map fun s => shear s.1 s.2.1 (-1 : R)).prod

/-- The product at parameter one is the image of the integral product. -/
theorem unitX_map (a z : Equiv.Perm (Fin n)) :
    unitX a z K = (unitX a z ℤ).map (Int.cast : ℤ → K) := by
  change _ = (Int.castRingHom K).mapMatrix (unitX a z ℤ)
  unfold unitX
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, shear_map, map_one]

/-- The inverse product at parameter one is the image of the integral product. -/
theorem unitYInv_map (a' z : Equiv.Perm (Fin n)) :
    unitYInv a' z K = (unitYInv a' z ℤ).map (Int.cast : ℤ → K) := by
  change _ = (Int.castRingHom K).mapMatrix (unitYInv a' z ℤ)
  unfold unitYInv
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, shear_map, map_neg, map_one]

/-- **The monomial form of `M(q)`.** If the parameters of the two charts are ratios of the
scalars `μ` and `μ'`, then `M(q)_{e,f}` is `μ_{e.row} X(1)_{e.row, f.row} μ_{f.row}⁻¹` times
`μ'_{f.col} Y(1)⁻¹_{f.col, e.col} μ'_{e.col}⁻¹`. -/
theorem paramMatrix_eq_conj (a a' z : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → K)
    (μ μ' : Fin n → K) (hμ : ∀ i, μ i ≠ 0) (hμ' : ∀ i, μ' i ≠ 0)
    (hx : ∀ s ∈ chartSteps a z, xPart (paramCount a z) q s.2.2 * μ s.2.1 = μ s.1)
    (hy : ∀ s ∈ chartSteps a' z, yPart (paramCount a z) q s.2.2 * μ' s.2.1 = μ' s.1)
    (e : LowerPos n) (f : AllowedPos z) :
    paramMatrix a a' z q e f =
      μ e.row * unitX a z K e.row f.1.row * (μ f.1.row)⁻¹ *
        (μ' f.1.col * unitYInv a' z K f.1.col e.col * (μ' e.col)⁻¹) := by
  have hX : shearX a z (xPart (paramCount a z) q) =
      diagonal μ * unitX a z K * diagonal (fun i => (μ i)⁻¹) := by
    rw [shearX, Incidence.shearList_eq_steps, ← List.map_reverse, unitX]
    have h := prod_shear_conj μ hμ 1 (xPart (paramCount a z) q) (chartSteps a z).reverse
      fun s hs => hx s (List.mem_reverse.mp hs)
    simp only [one_mul] at h
    exact h
  have hY : shearXInv a' z (yPart (paramCount a z) q) =
      diagonal μ' * unitYInv a' z K * diagonal (fun i => (μ' i)⁻¹) := by
    rw [shearXInv, shearListInv_eq_prod, unitYInv]
    have h := prod_shear_conj μ' hμ' (-1) (yPart (paramCount a z) q) (chartSteps a' z) hy
    simp only [neg_one_mul] at h
    exact h
  change shearX a z (xPart (paramCount a z) q) e.row f.1.row *
    shearXInv a' z (yPart (paramCount a z) q) f.1.col e.col = _
  rw [hX, hY]
  simp only [mul_diagonal, diagonal_mul]

end Chart

end Counting.RankSeven
