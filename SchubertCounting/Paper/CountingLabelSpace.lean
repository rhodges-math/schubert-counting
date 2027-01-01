module

public import SchubertCounting.Paper.CountingShearsChart
public import SchubertCounting.Paper.CountingLabelPositions

/-!
# The matrix `M(q)` of §2.6

For the shear products `X = X(x)` and `Y = Y(y)` of §2.4, `M(q)` is the `N × m` matrix of the
linear map `S ↦ X S Y⁻¹` from the space `𝒮` of (2.10) to the lower triangular matrices, in the
orders of the positions (lexicographic, as in Definition 2.15; the columns are `AllowedPos`).
* `shearListInv`, `shearXInv`: the inverse of a shear product, the shears with negated
  parameters in reverse order ("inversion of a shear just changes its sign").
* `spaceElem s`: the element `∑_f s_f E_f` of `𝒮`.
* `spaceMatrix a a' z x y`: the matrix `M`, with entries `X_{i, i'} (Y⁻¹)_{j', j}` at the output
  position `(i, j)` and the allowed position `(i', j')`; `paramMatrix a a' z q` for `q = (x, y)`.
* `mul_spaceElem_mul_apply`: `(X S Y⁻¹)_e = (M s)_e`.
* `paramMatrix_map`: `M` commutes with ring homomorphisms (evaluation of the parameters).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ}

section Ring

variable {Q : Type*} [Ring Q]

/-- The inverse of `shearList σ word choices q`: the inverse shears `I + E_{cp}(-q_j)` in reverse
order. -/
def shearListInv : Equiv.Perm (Fin n) → List (Fin (n - 1)) → List Bool → (ℕ → Q) →
    Matrix (Fin n) (Fin n) Q
  | _, [], _, _ => 1
  | _, _ :: _, [], _ => 1
  | σ, i :: word, true :: choices, q => shearListInv (σ * adjSwap i) word choices q
  | σ, i :: word, false :: choices, q =>
      shearListInv σ word choices (fun j => q (j + 1)) *
        shear (σ (letterRight i)) (σ (letterLeft i)) (-q 0)

/-- The root of a recorded shear has distinct letters. -/
theorem root_ne (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    σ (letterRight i) ≠ σ (letterLeft i) :=
  σ.injective.ne (letterLeft_ne_letterRight i).symm

/-- `shearListInv` is a right inverse of `shearList`. -/
theorem shearList_mul_shearListInv (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    shearList σ word choices q * shearListInv σ word choices q = 1 := by
  induction word generalizing σ choices q with
  | nil => simp [shearList, shearListInv]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearList, shearListInv]
    | cons c choices =>
      cases c with
      | true => exact ih _ _ _
      | false =>
        simp only [shearList, shearListInv]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shearList _ _ _ _), ih, Matrix.one_mul,
          shear_mul_shear (root_ne σ i), add_neg_cancel, shear_zero]

/-- `shearListInv` is a left inverse of `shearList`. -/
theorem shearListInv_mul_shearList (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    shearListInv σ word choices q * shearList σ word choices q = 1 := by
  induction word generalizing σ choices q with
  | nil => simp [shearList, shearListInv]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearList, shearListInv]
    | cons c choices =>
      cases c with
      | true => exact ih _ _ _
      | false =>
        simp only [shearList, shearListInv]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shear _ _ _), shear_mul_shear (root_ne σ i),
          neg_add_cancel, shear_zero, Matrix.one_mul, ih]

/-- The inverse `X(q)⁻¹` of the shear product of §2.4. -/
def shearXInv (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) : Matrix (Fin n) (Fin n) Q :=
  shearListInv 1 (insertionWord a) (scanChoices a z) q

/-- `X(q) X(q)⁻¹ = I`. -/
theorem shearX_mul_shearXInv (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    shearX a z q * shearXInv a z q = 1 :=
  shearList_mul_shearListInv _ _ _ _

/-- `X(q)⁻¹ X(q) = I`. -/
theorem shearXInv_mul_shearX (a z : Equiv.Perm (Fin n)) (q : ℕ → Q) :
    shearXInv a z q * shearX a z q = 1 :=
  shearListInv_mul_shearList _ _ _ _

end Ring

section Map

variable {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)

/-- Shears commute with ring homomorphisms. -/
theorem shear_map (i j : Fin n) (a : R) : (shear i j a).map φ = shear i j (φ a) := by
  ext r c
  simp only [shear, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- Shear products commute with ring homomorphisms. -/
theorem shearList_map (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → R) :
    (shearList σ word choices q).map φ = shearList σ word choices (φ ∘ q) := by
  induction word generalizing σ choices q with
  | nil => simp [shearList]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearList]
    | cons c choices =>
      cases c with
      | true => exact ih _ _ _
      | false =>
        simp only [shearList]
        rw [Matrix.map_mul, shear_map, ih]
        rfl

/-- Inverse shear products commute with ring homomorphisms. -/
theorem shearListInv_map (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → R) :
    (shearListInv σ word choices q).map φ = shearListInv σ word choices (φ ∘ q) := by
  induction word generalizing σ choices q with
  | nil => simp [shearListInv]
  | cons i word ih =>
    cases choices with
    | nil => simp [shearListInv]
    | cons c choices =>
      cases c with
      | true => exact ih _ _ _
      | false =>
        simp only [shearListInv]
        rw [Matrix.map_mul, shear_map, ih, map_neg]
        rfl

end Map

section Comm

variable {R : Type*} [CommRing R] {z : Equiv.Perm (Fin n)}

/-- The element `∑_f s_f E_f` of the space `𝒮` of (2.10) with coordinates `s`. -/
def spaceElem (s : AllowedPos z → R) : Matrix (Fin n) (Fin n) R := fun i j =>
  ∑ f : AllowedPos z, if f.1.row = i ∧ f.1.col = j then s f else 0

/-- **The matrix `M` of `S ↦ X S Y⁻¹`** (§2.6), for given `X` and `Y⁻¹`: the entry at the output
position `e` and the allowed position `f` is `X_{e.row, f.row} (Y⁻¹)_{f.col, e.col}`. -/
def spaceMap (X Yi : Matrix (Fin n) (Fin n) R) : Matrix (LowerPos n) (AllowedPos z) R :=
  fun e f => X e.row f.1.row * Yi f.1.col e.col

/-- `(X S Y⁻¹)_{ij} = ∑_f X_{i, f.row} s_f (Y⁻¹)_{f.col, j}` for `S = ∑_f s_f E_f`. -/
theorem mul_spaceElem_mul_apply (X Yi : Matrix (Fin n) (Fin n) R) (s : AllowedPos z → R)
    (i j : Fin n) :
    (X * spaceElem s * Yi) i j = ∑ f : AllowedPos z, X i f.1.row * Yi f.1.col j * s f := by
  have h1 : ∀ k, (X * spaceElem s) i k =
      ∑ f : AllowedPos z, if f.1.col = k then X i f.1.row * s f else 0 := by
    intro k
    simp only [Matrix.mul_apply, spaceElem, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hk : f.1.col = k
    · simp [hk, mul_ite]
    · simp [hk]
  rw [Matrix.mul_apply]
  simp only [h1, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- `(X S Y⁻¹)_e = (M s)_e` at every lower position `e`. -/
theorem mul_spaceElem_mul_eq (X Yi : Matrix (Fin n) (Fin n) R) (s : AllowedPos z → R)
    (e : LowerPos n) : (X * spaceElem s * Yi) e.row e.col = (spaceMap X Yi *ᵥ s) e := by
  rw [mul_spaceElem_mul_apply]
  rfl

/-- The parameters `x` of `X` in the list `q = (x, y)` of §2.6 (extended by `1`). -/
def xPart (dx : ℕ) {d : ℕ} (q : Fin d → R) : ℕ → R := fun j =>
  if h : j < d ∧ j < dx then q ⟨j, h.1⟩ else 1

/-- The parameters `y` of `Y` in the list `q = (x, y)` of §2.6 (extended by `1`). -/
def yPart (dx : ℕ) {d : ℕ} (q : Fin d → R) : ℕ → R := fun j =>
  if h : dx + j < d then q ⟨dx + j, h⟩ else 1

/-- The number `ℓ(w) = ℓ(v) + ℓ(u)` of shear parameters `q = (x, y)`. -/
def numParams (a a' z : Equiv.Perm (Fin n)) : ℕ := paramCount a z + paramCount a' z

/-- **The matrix `M(q)`** of §2.6 at the parameters `q = (x, y)`, `X = X(x)` for `(a, z)` and
`Y = Y(y)` for `(a', z)`. -/
def paramMatrix (a a' z : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → R) :
    Matrix (LowerPos n) (AllowedPos z) R :=
  spaceMap (shearX a z (xPart (paramCount a z) q)) (shearXInv a' z (yPart (paramCount a z) q))

/-- `M(q)` commutes with ring homomorphisms. -/
theorem paramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (a a' : Equiv.Perm (Fin n))
    {d : ℕ} (q : Fin d → R) :
    (paramMatrix a a' z q).map φ = paramMatrix a a' z (φ ∘ q) := by
  have hx : φ ∘ xPart (paramCount a z) q = xPart (paramCount a z) (φ ∘ q) := by
    funext j; simp only [Function.comp_apply, xPart]; split_ifs <;> simp
  have hy : φ ∘ yPart (paramCount a z) q = yPart (paramCount a z) (φ ∘ q) := by
    funext j; simp only [Function.comp_apply, yPart]; split_ifs <;> simp
  ext e f
  have h1 := congrFun (congrFun (shearList_map φ 1 (insertionWord a) (scanChoices a z)
    (xPart (paramCount a z) q)) e.row) f.1.row
  have h2 := congrFun (congrFun (shearListInv_map φ 1 (insertionWord a') (scanChoices a' z)
    (yPart (paramCount a z) q)) f.1.col) e.col
  simp only [Matrix.map_apply] at h1 h2
  simp only [Matrix.map_apply, paramMatrix, spaceMap, map_mul, shearX, shearXInv, h1, h2,
    hx, hy]

end Comm

end Counting
