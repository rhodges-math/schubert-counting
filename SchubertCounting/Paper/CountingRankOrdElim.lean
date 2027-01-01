module

public import SchubertCounting.Paper.CountingRankOrdExist

/-!
# Gaussian elimination over `D[[π]]`, continued

* `elim_step`: if `c = M 0 0` has least order among the nonzero entries of `M`, then
  `M = (1 + colMat ℓ) [[c, 0], [0, M'']] (1 + rowMat ρ)` with integral `ℓ_i = M_{i0} c⁻¹`,
  `ρ_j = c⁻¹ M_{0j}` and the Schur complement `M''_{ij} = M_{ij} - M_{i0} c⁻¹ M_{0j}`;
* `exists_diag_fin`, `exists_isOrdDet`: **every invertible square over `D((π))` has a
  determinant order**.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D]

/-- The order of `1` is `0`. -/
theorem ordZ_one : ordZ (1 : Laur D) = 0 :=
  ordZ_eq (fun j hj => by rw [coeffL_one, ite_eq_right (by omega)])
    (by rw [coeffL_one, ite_eq_left rfl]; exact one_ne_zero)

/-- If `ord c ≤ ord x`, then `x c⁻¹` and `c⁻¹ x` are integral. -/
theorem isIntL_mul_inv_of_le {x c : Laur D} (hc : c ≠ 0) (h : x ≠ 0 → ordZ c ≤ ordZ x) :
    IsIntL (x * c⁻¹) ∧ IsIntL (c⁻¹ * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_mul, mul_zero]
    exact ⟨isIntL_zero, isIntL_zero⟩
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hord : ordZ c⁻¹ = -ordZ c := by
    have := (ordZ_mul hc hci).1
    rw [mul_inv_cancel₀ hc, ordZ_one] at this
    omega
  have h' := h hx
  constructor
  · rw [isIntL_iff_ordZ (mul_ne_zero hx hci), (ordZ_mul hx hci).1, hord]; omega
  · rw [isIntL_iff_ordZ (mul_ne_zero hci hx), (ordZ_mul hci hx).1, hord]; omega

section Elim

variable {n : ℕ}

/-- The matrix with first column `(0, v)` and zeros elsewhere. -/
def colMat (v : Fin n → Laur D) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Laur D) := fun i j =>
  Fin.cases 0 (fun i' => Fin.cases (v i') (fun _ => 0) j) i

/-- The matrix with first row `(0, w)` and zeros elsewhere. -/
def rowMat (w : Fin n → Laur D) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Laur D) := fun i j =>
  Fin.cases (Fin.cases 0 (fun j' => w j') j) (fun _ => 0) i

/-- The first row of `colMat v` vanishes. -/
@[simp] theorem colMat_zero (v : Fin n → Laur D) (j : Fin (n + 1)) : colMat v 0 j = 0 := rfl
/-- The entries of `colMat v` below the corner in the first column are those of `v`. -/
@[simp] theorem colMat_succ_zero (v : Fin n → Laur D) (i : Fin n) : colMat v i.succ 0 = v i := rfl
/-- Below the first row, the entries of `colMat v` off the first column vanish. -/
@[simp] theorem colMat_succ_succ (v : Fin n → Laur D) (i j : Fin n) :
    colMat v i.succ j.succ = 0 := rfl
/-- The corner entry of `rowMat w` vanishes. -/
@[simp] theorem rowMat_zero_zero (w : Fin n → Laur D) : rowMat w 0 0 = 0 := rfl
/-- The entries of the first row of `rowMat w` after the corner are those of `w`. -/
@[simp] theorem rowMat_zero_succ (w : Fin n → Laur D) (j : Fin n) : rowMat w 0 j.succ = w j := rfl
/-- The rows of `rowMat w` below the first vanish. -/
@[simp] theorem rowMat_succ (w : Fin n → Laur D) (i : Fin n) (j : Fin (n + 1)) :
    rowMat w i.succ j = 0 := rfl

/-- If `X² = 0` then `1 + X` and `1 - X` are inverse. -/
theorem one_add_mul_one_add_neg {R : Type*} [Ring R] {X : R} (h : X * X = 0) :
    (1 + X) * (1 + -X) = 1 ∧ (1 + -X) * (1 + X) = 1 := by
  constructor <;>
  · simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, h, neg_zero, add_zero]
    abel

/-- An elementary column operation over `𝒪` is a unit over `𝒪`. -/
theorem isIntUnit_one_add_colMat {v : Fin n → Laur D} (hv : ∀ i, IsIntL (v i)) :
    IsIntUnit (1 + colMat v) := by
  have hsq : colMat v * colMat v = 0 := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  have hint : ∀ {w : Fin n → Laur D}, (∀ i, IsIntL (w i)) → IsIntMat (1 + colMat w) :=
    fun hw i j => isIntL_add (isIntMat_one i j) (by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact isIntL_zero
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hw i
        · exact isIntL_zero)
  have hneg : colMat (-v) = -colMat v := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
  obtain ⟨h1, h2⟩ := one_add_mul_one_add_neg hsq
  exact ⟨hint hv, 1 + colMat (-v), hint fun i => isIntL_neg (hv i), by rw [hneg]; exact h1,
    by rw [hneg]; exact h2⟩

/-- An elementary row operation over `𝒪` is a unit over `𝒪`. -/
theorem isIntUnit_one_add_rowMat {w : Fin n → Laur D} (hw : ∀ j, IsIntL (w j)) :
    IsIntUnit (1 + rowMat w) := by
  have hsq : rowMat w * rowMat w = 0 := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  have hint : ∀ {w : Fin n → Laur D}, (∀ i, IsIntL (w i)) → IsIntMat (1 + rowMat w) :=
    fun hw i j => isIntL_add (isIntMat_one i j) (by
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact isIntL_zero
        · exact hw j
      · exact isIntL_zero)
  have hneg : rowMat (-w) = -rowMat w := by
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
  obtain ⟨h1, h2⟩ := one_add_mul_one_add_neg hsq
  exact ⟨hint hw, 1 + rowMat (-w), hint fun i => isIntL_neg (hw i), by rw [hneg]; exact h1,
    by rw [hneg]; exact h2⟩

/-- **One elimination step**: clear the first column and row with the pivot `c = M 0 0`. -/
theorem elim_step (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Laur D)) (hc : M 0 0 ≠ 0) :
    M = (1 + colMat fun i => M i.succ 0 * (M 0 0)⁻¹) *
      blk (M 0 0) (fun i j => M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ) *
      (1 + rowMat fun j => (M 0 0)⁻¹ * M 0 j.succ) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, blk, colMat, rowMat, mul_assoc,
      mul_inv_cancel_left₀ hc, inv_mul_cancel₀ hc]

end Elim

/-- A unit over `𝒪` is invertible. -/
theorem IsIntUnit.isUnit {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m (Laur D)}
    (hP : IsIntUnit P) : IsUnit P := by
  obtain ⟨-, P', -, h1, h2⟩ := hP
  exact ⟨⟨P, P', h1, h2⟩, rfl⟩

/-- If `P X Q` is invertible with `P`, `Q` invertible, so is `X`. -/
theorem isUnit_of_mul_mul {m : Type*} [Fintype m] [DecidableEq m] {P X Q : Matrix m m (Laur D)}
    (hP : IsUnit P) (hQ : IsUnit Q) (h : IsUnit (P * X * Q)) : IsUnit X := by
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  have : X = ((p⁻¹ : (Matrix m m (Laur D))ˣ) : Matrix m m (Laur D)) *
      ((p : Matrix m m (Laur D)) * X * (q : Matrix m m (Laur D))) *
      ((q⁻¹ : (Matrix m m (Laur D))ˣ) : Matrix m m (Laur D)) := by
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [this]
  exact ((Units.isUnit _).mul h).mul (Units.isUnit _)

/-- The lower right block of an invertible `[[a, 0], [0, B]]` is invertible. -/
theorem isUnit_of_blk {n : ℕ} {a : Laur D} {B : Matrix (Fin n) (Fin n) (Laur D)}
    (h : IsUnit (blk a B)) : IsUnit B := by
  rw [isUnit_iff_mulVec_eq_zero] at h ⊢
  intro v hv
  have h0 := h (Fin.cons 0 v) (by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using this)
  funext i
  simpa using congrFun h0 i.succ

/-- **Gaussian elimination**: an invertible square of size `n` is `P diag(π^{μ_i}) Q` with `P`,
`Q` units over `𝒪`. -/
theorem exists_diag_fin : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (Laur D)), IsUnit M →
    ∃ (P Q : Matrix (Fin n) (Fin n) (Laur D)) (μ : Fin n → ℤ), IsIntUnit P ∧ IsIntUnit Q ∧
      M = P * diagonal (fun i => piPow (μ i)) * Q
  | 0, M, _ => ⟨1, 1, fun _ => 0, isIntUnit_one, isIntUnit_one, Subsingleton.elim _ _⟩
  | n + 1, M, hM => by
    classical
    have hne :
        (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => M p.1 p.2 ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : M = 0 := Matrix.ext fun i j => not_not.mp (h (Finset.mem_univ (i, j)))
      rw [this] at hM
      exact not_isUnit_zero hM
    obtain ⟨⟨i0, j0⟩, h0, hmin⟩ := Finset.exists_min_image _ (fun p => ordZ (M p.1 p.2)) hne
    have h0' : M i0 j0 ≠ 0 := (Finset.mem_filter.mp h0).2
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j0
    let M1 := M.submatrix σ τ
    have hM1 : M = permMat σ * M1 * permMat τ := by
      refine Matrix.ext fun i j => ?_
      rw [mul_permMat, permMat_mul]
      simp only [M1, Matrix.submatrix_apply, σ, τ, Equiv.swap_apply_self, Equiv.apply_symm_apply]
    have hc : M1 0 0 ≠ 0 := by
      simpa [M1, σ, τ, Equiv.swap_apply_left] using h0'
    have hmin1 : ∀ i j, M1 i j ≠ 0 → ordZ (M1 0 0) ≤ ordZ (M1 i j) := fun i j hij => by
      have := hmin (σ i, τ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      simpa [M1, σ, τ, Equiv.swap_apply_left] using this
    have hstep := elim_step M1 hc
    set c := M1 0 0 with hcdef
    set M'' : Matrix (Fin n) (Fin n) (Laur D) := fun i j =>
      M1 i.succ j.succ - M1 i.succ 0 * c⁻¹ * M1 0 j.succ with hM''def
    have hL : IsIntUnit (1 + colMat fun i => M1 i.succ 0 * c⁻¹) :=
      isIntUnit_one_add_colMat fun i => (isIntL_mul_inv_of_le hc (hmin1 _ _)).1
    have hR : IsIntUnit (1 + rowMat fun j => c⁻¹ * M1 0 j.succ) :=
      isIntUnit_one_add_rowMat fun j => (isIntL_mul_inv_of_le hc (hmin1 _ _)).2
    have hM1u : IsUnit M1 := isUnit_of_mul_mul (isIntUnit_permMat σ).isUnit
      (isIntUnit_permMat τ).isUnit (hM1 ▸ hM)
    have hB : IsUnit (blk c M'') := isUnit_of_mul_mul hL.isUnit hR.isUnit (hstep ▸ hM1u)
    obtain ⟨P'', Q'', μ'', hP'', hQ'', hM''⟩ := exists_diag_fin n M'' (isUnit_of_blk hB)
    obtain ⟨u, hu, hru, hcu⟩ := eq_piPow_mul_unit hc
    obtain ⟨hu', -⟩ := isIntL_inv hu hru
    have hu0 : u ≠ 0 := fun h => hru (by rw [h]; rfl)
    refine ⟨permMat σ * (1 + colMat fun i => M1 i.succ 0 * c⁻¹) * blk u P'',
      blk 1 Q'' * (1 + rowMat fun j => c⁻¹ * M1 0 j.succ) * permMat τ, Fin.cons (ordZ c) μ'',
      ((isIntUnit_permMat σ).mul hL).mul
        (isIntUnit_blk hu hu' (mul_inv_cancel₀ hu0) (inv_mul_cancel₀ hu0) hP''),
      ((isIntUnit_blk isIntL_one isIntL_one (mul_one 1) (mul_one 1) hQ'').mul hR).mul
        (isIntUnit_permMat τ), ?_⟩
    have hblk : blk u P'' * blk (piPow (ordZ c)) (diagonal fun i => piPow (μ'' i)) * blk 1 Q'' =
        blk c M'' := by
      rw [blk_mul, blk_mul, mul_one, ← hM'', ← piPow_comm, ← hcu]
    have hblk' : ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) (Laur D),
        blk u P'' * (blk (piPow (ordZ c)) (diagonal fun i => piPow (μ'' i)) * (blk 1 Q'' * X)) =
          blk c M'' * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hblk]
    rw [← blk_diag]
    conv_lhs => rw [hM1, hstep]
    simp only [Matrix.mul_assoc]
    rw [hblk']

/-- **Every invertible square over `D((π))` has a determinant order.** -/
theorem exists_isOrdDet {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (Laur D)}
    (hM : IsUnit M) : ∃ d, IsOrdDet M d := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  obtain ⟨P, Q, μ, hP, hQ, h⟩ := exists_diag_fin _ (M.submatrix e e) (isUnit_submatrix hM e)
  have h1 := (show IsOrdDet (M.submatrix e e) (∑ i, μ i) from ⟨P, Q, μ, hP, hQ, h, rfl⟩).submatrix
    e.symm
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h1
  exact ⟨_, h1⟩

end Counting
