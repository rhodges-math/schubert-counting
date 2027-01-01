module

public import SchubertCounting.Paper.CountingPerturbUpdate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Schur complement of an update square

Eliminating the new variables uses a triangular square with identity diagonal. Its Schur
complement is the desired prefix submatrix, so the two determinants agree up to a fixed sign, also
in blocks. An additional observation in a prefix solve can be made an entry of an inverse by
adjoining one variable and one equation equating it to the desired final coordinate.

Blocks are `h × h` matrices over a commutative ring `R`, and `flatBlk` flattens a block matrix
(block index second, as in the block matching rule). With the rows and columns of the square
ordered as in `UIdx` (steps, inputs, observations) the sign is `+1`.
* `det_flatBlk_triangular`: the determinant of a block triangular matrix of blocks;
* `det_flat_square`: **the determinant of the update square is the prefix minor** on the pivot
  rows;
* `inv_flat_square_obs`: **an observation is an inverse entry**: the entry of the inverse square
  at an observation variable and a final equation is the entry of the observed rows times the
  inverse prefix minor.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {R : Type*} [CommRing R] {h : ℕ}

/-- Flattening a matrix of `h × h` blocks: entry `((a, x), (b, y))` is entry `(a, b)` of the
block `(x, y)`. -/
def flatBlk {α β : Type*} (X : Matrix α β (Matrix (Fin h) (Fin h) R)) :
    Matrix (Fin h × α) (Fin h × β) R := fun x y => X x.2 y.2 x.1 y.1

/-- Flattening is multiplicative. -/
theorem flatBlk_mul {α β γ : Type*} [Fintype β] (X : Matrix α β (Matrix (Fin h) (Fin h) R))
    (Y : Matrix β γ (Matrix (Fin h) (Fin h) R)) : flatBlk (X * Y) = flatBlk X * flatBlk Y := by
  ext x y
  simp only [flatBlk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  exact sum_comm

/-- Flattening the identity. -/
theorem flatBlk_one {α : Type*} [DecidableEq α] :
    flatBlk (1 : Matrix α α (Matrix (Fin h) (Fin h) R)) = 1 := by
  ext x y
  simp only [flatBlk, Matrix.one_apply]
  by_cases e : x.2 = y.2
  · rw [ite_eq_left e, Matrix.one_apply]
    by_cases e' : x.1 = y.1
    · rw [ite_eq_left e', ite_eq_left (Prod.ext e' e)]
    · rw [ite_eq_right e', ite_eq_right fun h' => e' (congrArg Prod.fst h')]
  · rw [ite_eq_right e, ite_eq_right fun h' => e (congrArg Prod.snd h'), Matrix.zero_apply]

/-- The flattened diagonal blocks of a block matrix along `b`. -/
def diagEquiv {ι α : Type*} (b : ι → α) (a : α) :
    Fin h × {x // b x = a} ≃ {p : Fin h × ι // b p.2 = a} where
  toFun z := ⟨(z.1, z.2.1), z.2.2⟩
  invFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The determinant of a block triangular matrix of blocks** is the product of the
determinants of its flattened diagonal blocks (`X x y = 0` when `b y < b x`). -/
theorem det_flatBlk_triangular {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [LinearOrder α] (X : Matrix ι ι (Matrix (Fin h) (Fin h) R)) (b : ι → α)
    (hX : ∀ x y, b y < b x → X x y = 0) :
    (flatBlk X).det = ∏ a : α, (flatBlk (X.toSquareBlock b a)).det := by
  have hB : (flatBlk X).BlockTriangular fun p => b p.2 := by
    intro p p' hlt
    simp only [flatBlk, hX _ _ hlt, Matrix.zero_apply]
  rw [hB.det_fintype]
  refine Fintype.prod_congr _ _ fun a => ?_
  exact (det_submatrix_equiv_self (diagEquiv b a) _).symm

/-- A diagonal block which is the identity contributes `1`. -/
theorem det_flatBlk_block_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (X : Matrix ι ι (Matrix (Fin h) (Fin h) R)) (b : ι → α) (a : α)
    (h1 : ∀ x y, b x = a → b y = a → X x y = if x = y then 1 else 0) :
    (flatBlk (X.toSquareBlock b a)).det = 1 := by
  have : X.toSquareBlock b a = 1 := by
    ext x y : 1
    rw [toSquareBlock_def, Matrix.toBlock_apply, h1 _ _ x.2 y.2, Matrix.one_apply]
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left (congrArg Subtype.val e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e (Subtype.ext e'))]
  rw [this, flatBlk_one, det_one]

namespace UpdSystem

variable {n m ℓ k : ℕ} (U : UpdSystem n m ℓ k)

local notation "Blk" => Matrix (Fin h) (Fin h) R

/-- The elimination matrix: the identity, except that the input columns are the solution. -/
def solT (q : Fin m → Blk) : Matrix (UIdx m ℓ k) (UIdx m ℓ k) Blk := fun x y =>
  match y with
  | .inr (.inl j) => U.sol q x j
  | y => if x = y then 1 else 0

/-- The block order for the elimination matrix, decreasing: inputs, steps, observations. -/
def keyT : UIdx m ℓ k → Fin (m + k + 1)
  | .inr (.inl _) => ⟨m + k, by omega⟩
  | .inl t => ⟨m + k - 1 - t, by omega⟩
  | .inr (.inr o) => ⟨k - 1 - o, by omega⟩

/-- The block order for the eliminated square, decreasing: steps, inputs, observations. -/
def keyS : UIdx m ℓ k → Fin (m + k + 1)
  | .inl t => ⟨m + k - t, by omega⟩
  | .inr (.inl _) => ⟨k, by omega⟩
  | .inr (.inr o) => ⟨k - 1 - o, by omega⟩

/-- The elimination matrix off the input columns is the identity. -/
theorem solT_ne_inl {q : Fin m → Blk} (x y : UIdx m ℓ k) (hy : ∀ j, y ≠ .inr (.inl j)) :
    U.solT q x y = if x = y then 1 else 0 := by
  rcases y with t | j | o
  · rfl
  · exact absurd rfl (hy j)
  · rfl

/-- The elimination matrix has determinant `1`. -/
theorem det_flat_solT (q : Fin m → Blk) : (flatBlk (U.solT q)).det = 1 := by
  rw [det_flatBlk_triangular (U.solT q) keyT]
  · refine prod_eq_one fun a _ => det_flatBlk_block_one _ _ _ fun x y hx hy => ?_
    rcases y with t | j | o
    · exact U.solT_ne_inl _ _ (fun j => Sum.inl_ne_inr)
    · rcases x with t' | i | o' <;> simp only [solT, sol]
      · simp only [keyT, Fin.ext_iff] at hx hy; omega
      · by_cases e : i = j
        · subst e; simp
        · rw [ite_eq_right e, ite_eq_right fun h' => e (by cases h'; rfl)]
      · simp only [keyT, Fin.ext_iff] at hx hy; omega
    · exact U.solT_ne_inl _ _ (fun j => by simp)
  · intro x y hlt
    have hy : ∀ j, y ≠ .inr (.inl j) := by
      rintro j rfl
      rcases x with t | i | o <;> simp only [keyT, Fin.lt_def] at hlt <;> omega
    rw [U.solT_ne_inl _ _ hy, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ hlt

/-- The square times the elimination matrix. -/
theorem square_mul_solT (q : Fin m → Blk) (x y : UIdx m ℓ k) :
    (U.square q * U.solT q) x y =
      match y with
      | .inr (.inl j) => (U.square q * U.sol q) x j
      | y => U.square q x y := by
  rcases y with t | j | o
  · simp only [Matrix.mul_apply, solT, mul_ite, mul_one, mul_zero, sum_ite_eq']
    simp
  · rfl
  · simp only [Matrix.mul_apply, solT, mul_ite, mul_one, mul_zero, sum_ite_eq']
    simp

/-- The input columns of the square times the elimination matrix. -/
theorem square_mul_solT_piv (q : Fin m → Blk) (x : UIdx m ℓ k) (j : Fin ℓ) :
    (U.square q * U.solT q) x (.inr (.inl j)) = (U.square q * U.sol q) x j := rfl

/-- The other columns of the square times the elimination matrix. -/
theorem square_mul_solT_ne (q : Fin m → Blk) (x y : UIdx m ℓ k) (hy : ∀ j, y ≠ .inr (.inl j)) :
    (U.square q * U.solT q) x y = U.square q x y := by
  rw [U.square_mul_solT q]
  rcases y with t | j | o
  · rfl
  · exact absurd rfl (hy j)
  · rfl

/-- An update equation has no entry at a later version. -/
theorem square_inl_inl (q : Fin m → Blk) {t t' : Fin m} (h : t < t') :
    U.square q (.inl t) (.inl t') = 0 := by
  have h' : (t : ℕ) ≤ t' := h.le
  simp only [square, entry]
  rw [ite_eq_right (fun e => h.ne (Sum.inl_injective e).symm), ite_eq_right (U.ver_ne_inl h'),
    ite_eq_right (U.ver_ne_inl h')]
  rfl

/-- The only entry in an observation column is in its own equation. -/
theorem square_obs (q : Fin m → Blk) {x : UIdx m ℓ k} {o : Fin k} (hx : x ≠ .inr (.inr o)) :
    U.square q x (.inr (.inr o)) = 0 := by
  rcases x with t | i | o'
  · simp only [square, entry]
    rw [ite_eq_right Sum.inr_ne_inl, ite_eq_right U.ver_ne_obs, ite_eq_right U.ver_ne_obs]
    rfl
  · simp only [square, entry]
    rw [ite_eq_right U.ver_ne_obs]
    rfl
  · simp only [square, entry]
    rw [ite_eq_right (Ne.symm hx), ite_eq_right U.ver_ne_obs]
    rfl

/-- The diagonal entries of the update and observation equations are `1`. -/
theorem square_diag (q : Fin m → Blk) (x : UIdx m ℓ k) (hx : ∀ j, x ≠ .inr (.inl j)) :
    U.square q x x = 1 := by
  rcases x with t | i | o
  · simp [square, entry, UEntry.eval]
  · exact absurd rfl (hx i)
  · simp [square, entry, UEntry.eval]

/-- The inclusion of the final equations. -/
def pivIncl : Matrix (UIdx m ℓ k) (Fin ℓ) Blk := fun x j =>
  match x with
  | .inr (.inl i) => if i = j then 1 else 0
  | _ => 0

/-- **The square applied to the solution** is the inclusion of the prefix minor. -/
theorem square_mul_sol_eq (q : Fin m → Blk) :
    U.square q * U.sol q = pivIncl * U.pivMinor q := by
  ext1 x j
  rw [U.square_mul_sol q x j]
  rcases x with t | i | o
  · simp [Matrix.mul_apply, pivIncl]
  · simp only [Matrix.mul_apply, pivIncl, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true]
  · simp [Matrix.mul_apply, pivIncl]

/-- The inputs form a single block of `keyS`. -/
noncomputable def pivEquiv : Fin ℓ ≃ {x : UIdx m ℓ k // keyS x = ⟨k, by omega⟩} :=
  Equiv.ofBijective (fun i => ⟨.inr (.inl i), rfl⟩) ⟨fun i j e => by
    simpa using congrArg Subtype.val e, fun x => by
    rcases x with ⟨t | i | o, hx⟩
    · simp only [keyS, Fin.ext_iff] at hx; omega
    · exact ⟨i, rfl⟩
    · simp only [keyS, Fin.ext_iff] at hx; omega⟩

/-- **The determinant of the update square is the prefix minor** on the pivot rows (the Schur
complement of the triangular elimination of the updated variables). -/
theorem det_flat_square (q : Fin m → Blk) :
    (flatBlk (U.square q)).det = (flatBlk (U.pivMinor q)).det := by
  have hT := U.det_flat_solT q
  have hprod : (flatBlk (U.square q * U.solT q)).det = (flatBlk (U.pivMinor q)).det := by
    rw [det_flatBlk_triangular (U.square q * U.solT q) keyS]
    · rw [Fintype.prod_eq_single (⟨k, by omega⟩ : Fin (m + k + 1))]
      · rw [← det_submatrix_equiv_self
          (Equiv.prodCongr (Equiv.refl (Fin h)) (pivEquiv (m := m) (ℓ := ℓ) (k := k)))]
        congr 1
        ext ⟨c, i⟩ ⟨d, j⟩
        simp only [flatBlk, submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
          toSquareBlock_def, pivEquiv]
        exact congrFun (congrFun (U.square_mul_sol q (.inr (.inl i)) j) c) d
      · intro a ha
        refine det_flatBlk_block_one _ _ _ fun x y hx hy => ?_
        rcases x with t | i | o <;> rcases y with t' | j | o'
        · simp only [keyS, Fin.ext_iff] at hx hy
          have e : t = t' := Fin.ext (by omega)
          subst e
          rw [ite_eq_left rfl, U.square_mul_solT_ne q _ _ (fun j => Sum.inl_ne_inr)]
          exact U.square_diag q _ (fun j => Sum.inl_ne_inr)
        · simp only [keyS, Fin.ext_iff] at hx hy; exact absurd (Fin.ext (by omega)) ha
        · simp only [keyS, Fin.ext_iff] at hx hy; omega
        · simp only [keyS, Fin.ext_iff] at hx hy; exact absurd (Fin.ext (by omega)) ha
        · simp only [keyS, Fin.ext_iff] at hx hy
          exact absurd (Fin.ext (show (a : ℕ) = k by omega)) ha
        · simp only [keyS, Fin.ext_iff] at hx hy; exact absurd (Fin.ext (by omega)) ha
        · simp only [keyS, Fin.ext_iff] at hx hy; omega
        · simp only [keyS, Fin.ext_iff] at hx hy; exact absurd (Fin.ext (by omega)) ha
        · simp only [keyS, Fin.ext_iff] at hx hy
          have e : o = o' := Fin.ext (by omega)
          subst e
          rw [ite_eq_left rfl, U.square_mul_solT_ne q _ _ (fun j => by simp)]
          exact U.square_diag q _ (fun j => by simp)
    · intro x y hlt
      rcases y with t' | j | o'
      · rw [U.square_mul_solT_ne q _ _ (fun j => Sum.inl_ne_inr)]
        rcases x with t | i | o <;> simp only [keyS, Fin.lt_def] at hlt
        · exact U.square_inl_inl q (Fin.lt_def.2 (by omega))
        · omega
        · omega
      · rw [U.square_mul_solT_piv q]
        rcases x with t | i | o <;> simp only [keyS, Fin.lt_def] at hlt
        · exact U.square_mul_sol q _ j
        · omega
        · omega
      · rw [U.square_mul_solT_ne q _ _ (fun j => by simp)]
        refine U.square_obs q fun e => ?_
        subst e
        exact lt_irrefl _ hlt
  rw [flatBlk_mul, det_mul, hT, mul_one] at hprod
  exact hprod

/-- **An observation is an inverse entry**: in the inverse of the update square, the entry at the
`o`th observation variable and the `j`th final equation is entry `(o, j)` of the observed rows
times the inverse prefix minor. -/
theorem inv_flat_square_obs (q : Fin m → Blk) (hY : IsUnit (flatBlk (U.pivMinor q)).det)
    (a b : Fin h) (o : Fin k) (j : Fin ℓ) :
    (flatBlk (U.square q))⁻¹ (a, .inr (.inr o)) (b, .inr (.inl j)) =
      (flatBlk (U.obsRows q) * (flatBlk (U.pivMinor q))⁻¹) (a, o) (b, j) := by
  set S := flatBlk (U.square q)
  set Y := flatBlk (U.pivMinor q)
  set So := flatBlk (U.sol q)
  set E := flatBlk (pivIncl (m := m) (ℓ := ℓ) (k := k) (R := R) (h := h))
  have hS : IsUnit S.det := by rw [U.det_flat_square q]; exact hY
  have key : S * So = E * Y := by
    simp only [S, So, E, Y]
    rw [← flatBlk_mul, ← flatBlk_mul, square_mul_sol_eq]
  have hinv : S⁻¹ * E = So * Y⁻¹ := by
    calc S⁻¹ * E = S⁻¹ * E * (Y * Y⁻¹) := by rw [mul_nonsing_inv _ hY, Matrix.mul_one]
      _ = S⁻¹ * (E * Y) * Y⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * So) * Y⁻¹ := by rw [key]
      _ = So * Y⁻¹ := by rw [← Matrix.mul_assoc S⁻¹, nonsing_inv_mul _ hS, Matrix.one_mul]
  have e1 : (S⁻¹ * E) (a, .inr (.inr o)) (b, j) = S⁻¹ (a, .inr (.inr o)) (b, .inr (.inl j)) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (b, .inr (.inl j))]
    · simp [E, flatBlk, pivIncl]
    · rintro ⟨c, z⟩ hz
      rcases z with t | i | o'
      · simp [E, flatBlk, pivIncl]
      · simp only [E, flatBlk, pivIncl]
        by_cases e : i = j
        · subst e
          have : c ≠ b := fun e => hz (by rw [e])
          simp [this]
        · simp [e]
      · simp [E, flatBlk, pivIncl]
  rw [← e1, hinv]
  simp only [Matrix.mul_apply]
  rfl

end UpdSystem

end Counting
