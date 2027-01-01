module

public import SchubertCounting.Paper.CountingJoinCongruenceWindows
public import SchubertCounting.Paper.CountingOrderDigitDouble

/-! # Coefficient precision through the two fixed-join updates -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {r c : Type*} {N M : ℕ}

/-- Insert a zero coefficient at every odd index. -/
def doubleCoeffWindow (S : Matrix (r × Fin N) c D) : Matrix (r × Fin (2 * N)) c D :=
  Matrix.of fun i j =>
    if i.2.val % 2 = 0 then S (i.1, ⟨i.2.val / 2, by omega⟩) j else 0

/-- Squaring the uniformizer doubles the exact coefficient precision. -/
theorem doubleCoeffWindow_eq (A : Matrix r c (Laur D)) :
    doubleCoeffWindow (truncColumns N A) = truncColumns (2 * N) (A.map orderLaurDouble) := by
  refine Matrix.ext fun ⟨i, d⟩ j => ?_
  change (if d.val % 2 = 0 then coeffL (A i j) (↑(d.val / 2) : ℤ) else 0) =
    coeffL (orderLaurDouble (A i j)) (d.val : ℤ)
  have hmod : (d.val : ℤ) % 2 = 0 ↔ d.val % 2 = 0 := by omega
  have hdiv : (d.val : ℤ) / 2 = (↑(d.val / 2) : ℤ) := by omega
  rw [orderLaurDouble_coeff]
  simp only [hmod, hdiv]

/-- Drop the specified leading positions and retain the requested output precision. -/
def dropCoeffWindow (d : ℕ) (S : Matrix (r × Fin N) c D) : Matrix (r × Fin M) c D :=
  Matrix.of fun i j => if h : d + i.2.val < N then S (i.1, ⟨d + i.2.val, h⟩) j else 0

/-- A shift within the available precision removes exactly that power of the uniformizer. -/
theorem dropCoeffWindow_eq (d : ℕ) (h : d + M ≤ N) (A : Matrix r c (Laur D)) :
    dropCoeffWindow (M := M) d (truncColumns N A) =
        truncColumns M (piScale (-((d : ℕ) : ℤ)) A) := by
  refine Matrix.ext fun ⟨i, e⟩ j => ?_
  have he : d + e.val < N := (Nat.add_lt_add_left e.isLt d).trans_le h
  change (if _hd : d + e.val < N then coeffL (A i j) (↑(d + e.val) : ℤ) else 0) =
    coeffL (piPow (-(d : ℤ)) * A i j) e.val
  rw [dite_eq_left he, coeffL_piPow_mul, Nat.cast_add]
  congr 1
  omega

/-- The raw displacement after a bit update lies from `b` through `3b`. -/
theorem bitUpdate_shift_bounds (b : ℕ) (δ : ℤ) (h : |δ| ≤ b) :
    b ≤ (2 * (b : ℤ) + δ).toNat ∧ (2 * (b : ℤ) + δ).toNat ≤ 3 * b := by
  have hd := abs_le.mp h
  omega

variable [Fintype r] [Fintype c] [DecidableEq D]

/-- Read the first nonzero coefficient among all entries of the base window. -/
def coeffWindowOrder (S : Matrix (r × Fin N) c D) : WithTop ℕ :=
  Finset.univ.inf fun e : Fin N =>
    if ∃ i j, S (i, e) j ≠ 0 then ↑e.val else ⊤

/-- The order of a window is the first index with a nonzero slice. -/
theorem coeffWindowOrder_eq (S : Matrix (r × Fin N) c D) (d : Fin N)
    (hfirst : ∃ i j, S (i, d) j ≠ 0)
    (hzero : ∀ (e : Fin N), e < d → ∀ i j, S (i, e) j = 0) :
    coeffWindowOrder S = (d.val : WithTop ℕ) := by
  apply le_antisymm
  · exact (Finset.inf_le (Finset.mem_univ d)).trans_eq (ite_eq_left hfirst)
  · refine Finset.le_inf fun e _ => ?_
    split_ifs with he
    · have h : d ≤ e := by
        by_contra! h
        obtain ⟨i, j, hj⟩ := he
        exact hj (hzero e h i j)
      exact WithTop.coe_le_coe.mpr h
    · exact le_top

/-- Find the normalization shift from the base and use it for every point in the table. -/
def normalizeCoeffTables {t : Type*} {rows cols : t → Type*} (base : t)
    [Fintype (rows base)] [Fintype (cols base)] (S : ∀ p, Matrix (rows p × Fin N) (cols p) D) :
    Option (ℕ × (∀ p, Matrix (rows p × Fin M) (cols p) D)) :=
  (coeffWindowOrder (S base)).recTopCoe none fun d => some (d, fun p => dropCoeffWindow d (S p))

/-- Normalizing the tables finds the first nonzero coefficient of the base block and shifts every
table by it. -/
theorem normalizeCoeffTables_eq {t : Type*} {rows cols : t → Type*} (base : t)
    [Fintype (rows base)] [Fintype (cols base)] (A : ∀ p, Matrix (rows p) (cols p) (Laur D))
    (d : Fin N) (hM : d.val + M ≤ N)
    (hfirst : ∃ i j, coeffL (A base i j) d.val ≠ 0)
    (hzero : ∀ (e : Fin N), e < d → ∀ i j, coeffL (A base i j) e.val = 0) :
    normalizeCoeffTables base (fun p => truncColumns N (A p)) =
      some (d.val, fun p => truncColumns M (piScale (-(d.val : ℤ)) (A p))) := by
  unfold normalizeCoeffTables
  rw [coeffWindowOrder_eq _ d hfirst hzero]
  change some (d.val, fun p => dropCoeffWindow d.val (truncColumns N (A p))) = _
  exact congrArg (fun f => some (d.val, f)) (funext fun p => dropCoeffWindow_eq _ hM (A p))

end Counting.FixedJoin
