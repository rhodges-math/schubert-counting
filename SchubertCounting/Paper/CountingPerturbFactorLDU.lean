module

public import SchubertCounting.Paper.CountingThirdFlag

/-! # Elimination over a ring of blocks

Over any ring `Q` (for us, a ring of `h × h` blocks), a square matrix whose leading principal
squares are all invertible factors as `L D V`, with `L` lower unitriangular, `D` diagonal with
invertible entries and `V` upper unitriangular (`exists_lowerDiagUpper`). The proof eliminates
the first row and column: the corner entry `a` is invertible, and the Schur complement
`M' - c a⁻¹ b` again has invertible leading squares (`isUnit_schurFirst`), because the lower
right part of the inverse of each leading square of `M` inverts it.

This is the elimination behind the factorization (4.3) in blocks.
-/

@[expose] public section

namespace Counting

open Matrix

/-- A matrix indexed by `Fin (n + 1)` from its corner, first row, first column and the rest. -/
def borderMat {α : Type*} {n : ℕ} (a : α) (b c : Fin n → α) (M : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => α)
    (Fin.cases (motive := fun _ => α) a b j)
    (fun i' => Fin.cases (motive := fun _ => α) (c i') (M i') j) i

/-- The corner entry of a bordered matrix. -/
@[simp] theorem borderMat_zero_zero {α : Type*} {n : ℕ} (a : α) (b c : Fin n → α)
    (M : Matrix (Fin n) (Fin n) α) :
    borderMat a b c M 0 0 = a := rfl

/-- The first row of a bordered matrix. -/
@[simp] theorem borderMat_zero_succ {α : Type*} {n : ℕ} (a : α) (b c : Fin n → α)
    (M : Matrix (Fin n) (Fin n) α) (j : Fin n) :
    borderMat a b c M 0 j.succ = b j := rfl

/-- The first column of a bordered matrix. -/
@[simp] theorem borderMat_succ_zero {α : Type*} {n : ℕ} (a : α) (b c : Fin n → α)
    (M : Matrix (Fin n) (Fin n) α) (i : Fin n) :
    borderMat a b c M i.succ 0 = c i := rfl

/-- The interior of a bordered matrix. -/
@[simp] theorem borderMat_succ_succ {α : Type*} {n : ℕ} (a : α) (b c : Fin n → α)
    (M : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    borderMat a b c M i.succ j.succ = M i j := rfl

variable {Q : Type*} [Ring Q]

/-- An element with a left and a right inverse is a unit. -/
theorem isUnit_of_left_right {a b c : Q} (hb : b * a = 1) (hc : a * c = 1) : IsUnit a := by
  have hbc : b = c := by
    calc b = b * (a * c) := by rw [hc, mul_one]
      _ = c := by rw [← mul_assoc, hb, one_mul]
  exact ⟨⟨a, c, hc, hbc ▸ hb⟩, rfl⟩

/-- The Schur complement of the corner entry of a square indexed by `Fin (k + 1)`. -/
def schurFirst {k : ℕ} (N : Matrix (Fin (k + 1)) (Fin (k + 1)) Q) (ai : Q) :
    Matrix (Fin k) (Fin k) Q :=
  Matrix.of fun i j => N i.succ j.succ - N i.succ 0 * ai * N 0 j.succ

/-- **The Schur complement of an invertible corner entry is invertible** when the square is: the
lower right part of the inverse is its inverse. -/
theorem isUnit_schurFirst {k : ℕ} {N : Matrix (Fin (k + 1)) (Fin (k + 1)) Q} (hN : IsUnit N)
    {ai : Q} (ha : N 0 0 * ai = 1) (ha' : ai * N 0 0 = 1) : IsUnit (schurFirst N ai) := by
  obtain ⟨u, rfl⟩ := hN
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) Q := ↑u⁻¹
  have hBN : B * (u : Matrix (Fin (k + 1)) (Fin (k + 1)) Q) = 1 := u.inv_mul
  have hNB : (u : Matrix (Fin (k + 1)) (Fin (k + 1)) Q) * B = 1 := u.mul_inv
  set N : Matrix (Fin (k + 1)) (Fin (k + 1)) Q := ↑u
  have e1 : ∀ i j : Fin (k + 1), ∑ l : Fin k, B i l.succ * N l.succ j =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) Q) i j - B i 0 * N 0 j := fun i j => by
    have := congrFun (congrFun hBN i) j
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    rw [← this]
    abel
  have e2 : ∀ i j : Fin (k + 1), ∑ l : Fin k, N i l.succ * B l.succ j =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) Q) i j - N i 0 * B 0 j := fun i j => by
    have := congrFun (congrFun hNB i) j
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    rw [← this]
    abel
  refine isUnit_of_left_right (b := B.submatrix Fin.succ Fin.succ)
    (c := B.submatrix Fin.succ Fin.succ) ?_ ?_
  · ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, schurFirst, Matrix.of_apply, mul_sub,
      Finset.sum_sub_distrib]
    have h3 : ∑ l : Fin k, B i.succ l.succ * (N l.succ 0 * ai * N 0 j.succ) =
        (∑ l : Fin k, B i.succ l.succ * N l.succ 0) * ai * N 0 j.succ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [mul_assoc]
    rw [h3, e1, e1, Matrix.one_apply_ne (Fin.succ_ne_zero i), zero_sub, neg_mul, neg_mul,
      mul_assoc (B i.succ 0) (N 0 0), ha, mul_one, sub_neg_eq_add, sub_add_cancel]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun e => hij (Fin.succ_injective _ e))]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, schurFirst, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib]
    have h3 : ∑ l : Fin k, N i.succ 0 * ai * N 0 l.succ * B l.succ j.succ =
        N i.succ 0 * ai * ∑ l : Fin k, N 0 l.succ * B l.succ j.succ := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    rw [h3, e2, e2, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm, zero_sub, mul_neg,
      ← mul_assoc (N i.succ 0 * ai), mul_assoc (N i.succ 0) ai, ha', mul_one,
      sub_neg_eq_add, sub_add_cancel]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun e => hij (Fin.succ_injective _ e))]

/-- **Elimination in blocks.** Over any ring, a square matrix all of whose leading principal
squares are invertible factors as `L D V` with `L` lower unitriangular, `D` diagonal with
invertible entries and `V` upper unitriangular. -/
theorem exists_lowerDiagUpper : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) Q),
    (∀ k (hk : k ≤ n), IsUnit (M.submatrix (Fin.castLE hk) (Fin.castLE hk))) →
    ∃ L D V : Matrix (Fin n) (Fin n) Q, IsLowerUni L ∧ IsDiagUnit D ∧ IsUpperUni V ∧
      M = L * D * V
  | 0, M, _ => ⟨1, 1, 1, ⟨fun r => r.elim0, fun k => k.elim0⟩,
      ⟨fun r => r.elim0, fun k => k.elim0⟩, ⟨fun r => r.elim0, fun k => k.elim0⟩,
      Subsingleton.elim _ _⟩
  | n + 1, M, hM => by
    -- the corner entry is invertible
    have h1 := hM 1 (by omega)
    obtain ⟨u, hu⟩ := h1
    have hl := congrFun (congrFun u.inv_mul 0) 0
    have hr := congrFun (congrFun u.mul_inv 0) 0
    rw [hu, Matrix.mul_apply, Fin.sum_univ_one] at hl hr
    have ha : IsUnit (M 0 0) := isUnit_of_left_right hl hr
    set a := M 0 0
    set ai : Q := ↑ha.unit⁻¹
    have hai : a * ai = 1 := ha.mul_val_inv
    have hai' : ai * a = 1 := ha.val_inv_mul
    set S : Matrix (Fin n) (Fin n) Q :=
      Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * ai * M 0 j.succ
    have hS : ∀ k (hk : k ≤ n), IsUnit (S.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
      intro k hk
      have := isUnit_schurFirst (hM (k + 1) (by omega)) (ai := ai) hai hai'
      convert this using 1
      ext i j
      rfl
    obtain ⟨L', D', V', hL', hD', hV', hS'⟩ := exists_lowerDiagUpper S hS
    refine ⟨borderMat 1 0 (fun i => M i.succ 0 * ai) L', borderMat a 0 0 D',
      borderMat 1 (fun j => ai * M 0 j.succ) 0 V', ⟨fun r c => ?_, fun k => ?_⟩,
      ⟨fun r c => ?_, fun k => ?_⟩, ⟨fun r c => ?_, fun k => ?_⟩, ?_⟩
    · refine Fin.cases ?_ (fun r => ?_) r <;> refine Fin.cases ?_ (fun c => ?_) c <;> intro hrc
      · exact absurd hrc (lt_irrefl _)
      · rfl
      · exact absurd hrc (Fin.not_lt_zero _)
      · exact hL'.1 r c (Fin.succ_lt_succ_iff.mp hrc)
    · refine Fin.cases ?_ (fun k => ?_) k
      · rfl
      · exact hL'.2 k
    · refine Fin.cases ?_ (fun r => ?_) r <;> refine Fin.cases ?_ (fun c => ?_) c <;> intro hrc
      · exact absurd rfl hrc
      · rfl
      · rfl
      · exact hD'.1 r c (fun e => hrc (congrArg Fin.succ e))
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact ha
      · exact hD'.2 k
    · refine Fin.cases ?_ (fun r => ?_) r <;> refine Fin.cases ?_ (fun c => ?_) c <;> intro hrc
      · exact absurd hrc (lt_irrefl _)
      · exact absurd hrc (Fin.not_lt_zero _)
      · rfl
      · exact hV'.1 r c (Fin.succ_lt_succ_iff.mp hrc)
    · refine Fin.cases ?_ (fun k => ?_) k
      · rfl
      · exact hV'.2 k
    · have hS'' := fun i j => congrFun (congrFun hS' i) j
      simp only [S, Matrix.of_apply, Matrix.mul_apply] at hS''
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [borderMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · rfl
      · rw [← mul_assoc, hai, one_mul]
      · rw [mul_assoc, hai', mul_one]
      · rw [← hS'' i j, mul_assoc (M i.succ 0 * ai) a, ← mul_assoc a ai, hai, one_mul]
        abel

end Counting
