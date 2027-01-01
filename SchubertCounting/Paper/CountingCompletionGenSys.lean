module

public import SchubertCounting.Paper.CountingCompletionGenData
public import SchubertCounting.Paper.CountingRankOptBound
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Linear systems realizing matrices

A matrix `X` over `𝔻_K((π))` is **realized** by a system of size at most `N` with entries bounded
by `M` (`IsRealized a M N X`) if `X = Out S⁻¹ In` for a square `S` on at most `N` unknowns, input
columns `In` and output rows `Out`, all with entries of the form of `AffData` (`π^e` with
`|e| ≤ M` and `π^{a_i}U_i`, with scalar multipliers).

The constructions:
* sums of matrices: the systems side by side, outputs added (`IsRealized.add`, `isRealized_sum`);
* products: successive applications use separate unknowns for the intermediate outputs; the
  intermediate output `y = Out₁ u` is a block of new unknowns (`IsRealized.mul`);
* inverses: solve `X z = y` by the bordered square `[[S, -In], [Out, 0]]` (`IsRealized.inv`);
* constant factors on both sides (`IsRealized.const`) and `X ⊗ I_h` (`IsRealized.kron`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Blocks

variable {R : Type*} [Ring R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- Inverse of a block lower triangular square. -/
theorem fromBlocks_lower_inv {A Ai : Matrix m m R} {B Bi : Matrix n n R} (C : Matrix n m R)
    (h1 : A * Ai = 1) (h2 : Ai * A = 1) (h3 : B * Bi = 1) (h4 : Bi * B = 1) :
    fromBlocks A 0 C B * fromBlocks Ai 0 (-(Bi * C * Ai)) Bi = 1 ∧
      fromBlocks Ai 0 (-(Bi * C * Ai)) Bi * fromBlocks A 0 C B = 1 := by
  have h3' : ∀ Z : Matrix n m R, B * (Bi * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  constructor
  · rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h3, Matrix.mul_neg,
      Matrix.mul_assoc, h3', add_neg_cancel, neg_zero, fromBlocks_one]
  · rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h2, h4, Matrix.neg_mul,
      Matrix.mul_assoc, Matrix.mul_one, neg_add_cancel, fromBlocks_one]

end Blocks

section Kron

/-- `X ⊗ I_h`. -/
def kronI (h : ℕ) {α m n : Type*} [Zero α] (X : Matrix m n α) : Matrix (m × Fin h) (n × Fin h) α :=
  fun p q => if p.2 = q.2 then X p.1 q.1 else 0

variable {h : ℕ} {R : Type*} [Ring R] {m n l : Type*}

/-- `(X ⊗ I)(Y ⊗ I) = XY ⊗ I`. -/
theorem kronI_mul [Fintype n] (X : Matrix m n R) (Y : Matrix n l R) :
    kronI h X * kronI h Y = kronI h (X * Y) := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, kronI]
  simp only [kronI, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hpq : p.2 = q.2
  · simp only [hpq, ↓reduceIte]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single p.2 (fun b _ hb => by
      have hb' : b ≠ q.2 := hpq ▸ hb
      simp [hb']) (by simp)]
    simp [hpq]
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = q.2
    · subst h1
      simp [hpq]
    · simp [h1]

/-- `I ⊗ I = I`. -/
theorem kronI_one [DecidableEq m] : kronI h (1 : Matrix m m R) = 1 := by
  ext p q
  simp only [kronI, Matrix.one_apply, Prod.ext_iff]
  by_cases h2 : p.2 = q.2 <;> simp [h2]

/-- `⊗ I` commutes with entrywise maps fixing `0`. -/
theorem kronI_map {α β : Type*} [Zero α] [Zero β] (X : Matrix m n α) (f : α → β) (hf : f 0 = 0) :
    (kronI h X).map f = kronI h (X.map f) := by
  ext p q
  simp only [kronI, Matrix.map_apply]
  split_ifs <;> simp [hf]

end Kron

section Data

variable {K : Type*} [Field K] {r : ℕ}

/-- The identity square as data. -/
noncomputable def oneD (σ : Type*) [DecidableEq σ] : Matrix σ σ (AffData K r) :=
  diagonal fun _ => AffData.pw 1 0

/-- Every entry of a data matrix is bounded by `M`. -/
def BddM (M : ℕ) {m n : Type*} (A : Matrix m n (AffData K r)) : Prop := ∀ i j, (A i j).Bdd M

variable {M : ℕ} {m n m' n' : Type*}

/-- The zero matrix is bounded. -/
theorem bddM_zero : BddM M (0 : Matrix m n (AffData K r)) := fun _ _ => AffData.bdd_zero

/-- The identity data matrix is bounded. -/
theorem bddM_oneD [DecidableEq m] : BddM M (oneD (K := K) (r := r) m) := fun i j => by
  by_cases h : i = j
  · subst h
    rw [oneD, diagonal_apply_eq]
    exact AffData.bdd_pw 1 (by simp)
  · rw [oneD, diagonal_apply_ne _ h]
    exact AffData.bdd_zero

/-- Bounds are preserved by negation. -/
theorem BddM.neg {A : Matrix m n (AffData K r)} (h : BddM M A) : BddM M (-A) :=
  fun i j => (h i j).neg

/-- Bounds of block matrices. -/
theorem BddM.fromBlocks {A : Matrix m n (AffData K r)} {B : Matrix m n' (AffData K r)}
    {C : Matrix m' n (AffData K r)} {D : Matrix m' n' (AffData K r)} (hA : BddM M A)
    (hB : BddM M B) (hC : BddM M C) (hD : BddM M D) : BddM M (Matrix.fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [hA i j, hB i j, hC i j, hD i j]

/-- Bounds of stacked rows. -/
theorem BddM.fromRows {A : Matrix m n (AffData K r)} {C : Matrix m' n (AffData K r)}
    (hA : BddM M A) (hC : BddM M C) : BddM M (Matrix.fromRows A C) := by
  rintro (i | i) j
  exacts [hA i j, hC i j]

/-- Bounds of stacked columns. -/
theorem BddM.fromCols {A : Matrix m n (AffData K r)} {B : Matrix m n' (AffData K r)}
    (hA : BddM M A) (hB : BddM M B) : BddM M (Matrix.fromCols A B) := by
  rintro i (j | j)
  exacts [hA i j, hB i j]

variable (a : Fin r → ℤ)

/-- Evaluation of zero. -/
theorem evL_zero : AffData.evL a (0 : AffData K r) = 0 := AffData.ev_zero _ _ _

/-- Evaluation of the zero matrix. -/
theorem map_evL_zero : (0 : Matrix m n (AffData K r)).map (AffData.evL a) = 0 :=
  Matrix.map_zero _ (evL_zero a)

/-- Evaluation commutes with negation. -/
theorem map_evL_neg (A : Matrix m n (AffData K r)) :
    (-A).map (AffData.evL a) = -A.map (AffData.evL a) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.neg_apply, AffData.evL, AffData.ev_neg]

/-- The identity data matrix evaluates to the identity. -/
theorem map_oneD [DecidableEq m] : (oneD (K := K) (r := r) m).map (AffData.evL a) = 1 := by
  rw [oneD, diagonal_map (evL_zero a)]
  simp only [AffData.evL, AffData.ev_pw, map_one, one_mul, piPow_zero, diagonal_one]

/-- `X = Out S⁻¹ In` for a system on at most `N` unknowns whose entries are bounded by `M`. -/
def IsRealized (M N : ℕ) {m n : Type} (X : Matrix m n (Laur (SkewD K r))) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (S : Matrix σ σ (AffData K r))
    (In : Matrix σ n (AffData K r)) (Out : Matrix m σ (AffData K r))
    (Si : Matrix σ σ (Laur (SkewD K r))), Fintype.card σ ≤ N ∧ BddM M S ∧ BddM M In ∧
    BddM M Out ∧ S.map (AffData.evL a) * Si = 1 ∧ Si * S.map (AffData.evL a) = 1 ∧
    X = Out.map (AffData.evL a) * Si * In.map (AffData.evL a)

variable {a}

/-- Realizations with `N` unknowns have at most `N' ≥ N`. -/
theorem IsRealized.mono {N N' : ℕ} {m n : Type} {X : Matrix m n (Laur (SkewD K r))}
    (h : IsRealized a M N X) (hN : N ≤ N') : IsRealized a M N' X := by
  obtain ⟨σ, i1, i2, S, In, Out, Si, hc, h1⟩ := h
  exact ⟨σ, i1, i2, S, In, Out, Si, hc.trans hN, h1⟩

variable (a) in
/-- A data matrix is realized by the identity square on its columns. -/
theorem isRealized_data {m n : Type} [Fintype n] [DecidableEq n] (A : Matrix m n (AffData K r))
    (hA : BddM M A) : IsRealized a M (Fintype.card n) (A.map (AffData.evL a)) :=
  ⟨n, inferInstance, inferInstance, oneD n, oneD n, A, 1, le_rfl, bddM_oneD, bddM_oneD, hA,
    by rw [map_oneD, Matrix.one_mul], by rw [map_oneD, Matrix.one_mul],
    by rw [map_oneD, Matrix.mul_one, Matrix.mul_one]⟩

variable (a) in
/-- The zero matrix needs no unknowns. -/
theorem isRealized_zero {m n : Type} : IsRealized a M 0 (0 : Matrix m n (Laur (SkewD K r))) :=
  ⟨Empty, inferInstance, inferInstance, 0, 0, 0, 0, by simp, bddM_zero, bddM_zero, bddM_zero,
    Matrix.ext fun i _ => i.elim, Matrix.ext fun i _ => i.elim,
    by rw [map_evL_zero, Matrix.zero_mul, Matrix.zero_mul]⟩

/-- **Sums**: the two systems side by side, outputs added. -/
theorem IsRealized.add {N₁ N₂ : ℕ} {m n : Type} {X Y : Matrix m n (Laur (SkewD K r))}
    (hX : IsRealized a M N₁ X) (hY : IsRealized a M N₂ Y) : IsRealized a M (N₁ + N₂) (X + Y) := by
  obtain ⟨σ₁, _, _, S₁, I₁, O₁, Si₁, hc₁, hS₁, hI₁, hO₁, h₁, h₁', rfl⟩ := hX
  obtain ⟨σ₂, _, _, S₂, I₂, O₂, Si₂, hc₂, hS₂, hI₂, hO₂, h₂, h₂', rfl⟩ := hY
  refine ⟨σ₁ ⊕ σ₂, inferInstance, inferInstance, Matrix.fromBlocks S₁ 0 0 S₂,
    Matrix.fromRows I₁ I₂, Matrix.fromCols O₁ O₂, Matrix.fromBlocks Si₁ 0 0 Si₂, ?_,
    hS₁.fromBlocks bddM_zero bddM_zero hS₂, hI₁.fromRows hI₂, hO₁.fromCols hO₂, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    omega
  · rw [fromBlocks_map, map_evL_zero, map_evL_zero, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h₁, h₂, fromBlocks_one]
  · rw [fromBlocks_map, map_evL_zero, map_evL_zero, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h₁', h₂', fromBlocks_one]
  · rw [fromRows_map, fromCols_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add]

variable (a) in
/-- **Sums**: separate systems side by side. -/
theorem isRealized_sum {m n : Type} {α : Type*} (s : Finset α) (N : α → ℕ)
    {X : α → Matrix m n (Laur (SkewD K r))} (h : ∀ t ∈ s, IsRealized a M (N t) (X t)) :
    IsRealized a M (∑ t ∈ s, N t) (∑ t ∈ s, X t) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty]
    exact isRealized_zero a
  · intro t s ht ih h
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self t s)).add (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

end Data

end Counting
