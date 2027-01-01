module

public import SchubertCounting.Paper.CountingDifferentialUnique
public import SchubertCounting.Paper.CountingTangentChart
public import SchubertCounting.Paper.CountingTangentDiagonal
public import SchubertCounting.Paper.CountingTangentOneChart
public import SchubertCounting.Paper.CountingFormsUnitri

/-!
# The rows of `Γ` at a point of the three charts

The infinitesimal diagonal action `Γ` has one row per position of the output list `Q`: the rows
`ρ_j` of the three charts (`chartRows`, the roots of the forward scan), acting on the left factor
`l` for `x, ζ` and on the right factor `r` for `y`, and the rows `l_{n+1-j} - Ad_{τ_j}(r_j)` of the
diagonal factor. `ChartPoint.rows` assembles them, with indices `Sum.inl k` for `l_k` and
`Sum.inr k` for `r_k`. Indices here start at `0`, so the row of `τ_j` reads `l_{n-1-j}`.

`chartDiff_rowDir` is the infinitesimal form of R-TE1: in the directions `ρ_j(l)` the chart
moves by `l g - g l'`, `l' = l ∘ σ` for the selected permutation `σ`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- The directions `ρ_j(l)` of a list of rows, extended by zero. -/
def rowDir : List (DiagRow (Fin n) R h) → (Fin n → Matrix (Fin h) (Fin h) R) → ℕ →
    Matrix (Fin h) (Fin h) R
  | [], _ => fun _ => 0
  | r :: rs, l => consSeq (rowAct r l) (rowDir rs l)

/-- `rowDir` by position. -/
theorem rowDir_apply (rs : List (DiagRow (Fin n) R h)) (l : Fin n → Matrix (Fin h) (Fin h) R)
    (k : ℕ) : rowDir rs l k = if hk : k < rs.length then rowAct rs[k] l else 0 := by
  induction rs generalizing k with
  | nil => simp [rowDir]
  | cons r rs ih =>
    cases k with
    | zero => simp [rowDir]
    | succ k => simp [rowDir, consSeq, ih]

/-- A chart has one row per omission. -/
theorem chartRows_length (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))) (ch : List Bool)
    (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ) : (chartRows σ w ch u).length = omitCount w ch := by
  induction w generalizing σ ch u with
  | nil => simp [chartRows, omitCount]
  | cons i w ih =>
    cases ch with
    | nil => simp [chartRows, omitCount]
    | cons b ch => cases b <;> simp [chartRows, omitCount, ih]

/-- The commutator of a diagonal matrix with a shear. -/
theorem diagonal_mul_shear_sub {Q : Type*} [Ring Q] (d : Fin n → Q) {c p : Fin n} (hcp : c ≠ p)
    (q : Q) : diagonal d * shear c p q =
      shear c p q * diagonal d + single c p (d c * q - q * d p) := by
  ext r k
  simp only [shear, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, single_apply,
    Matrix.one_apply, Matrix.add_mul]
  by_cases h1 : c = r ∧ p = k
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hcp]
  · simp only [h1, ite_false, add_zero]
    split_ifs <;> simp_all

/-- **The chart in the diagonal directions** (infinitesimal R-TE1): in the directions `ρ_j(l)` of
its rows, the product of the factors of Construction 2.22 moves by
`diag(l ∘ σ) g - g diag(l ∘ σ ρ)`. -/
theorem chartDiff_rowDir (σ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))) (ch : List Bool)
    (u : ℕ → (Matrix (Fin h) (Fin h) R)ˣ) (l : Fin n → Matrix (Fin h) (Fin h) R) :
    chartDiff w ch (unitVals u) (rowDir (chartRows σ w ch u) l) =
      diagonal (fun k => l (σ k)) * factorProd w ch (unitVals u) -
        factorProd w ch (unitVals u) * diagonal fun k => l ((σ * selPerm w ch) k) := by
  induction w generalizing σ ch u with
  | nil => simp [chartDiff, factorProd, selPerm]
  | cons i w ih =>
    cases ch with
    | nil => simp [chartDiff, factorProd, selPerm]
    | cons b ch =>
      cases b with
      | true =>
        simp only [chartRows, chartDiff, factorProd, selPerm]
        rw [ih, Matrix.mul_sub, ← Matrix.mul_assoc (diagonal fun k => l (σ k)),
          diagonal_mul_permBlock]
        simp only [Equiv.Perm.mul_apply, Matrix.mul_assoc]
      | false =>
        simp only [chartRows, chartDiff, factorProd, selPerm, rowDir, consSeq_zero,
          consSeq_succ_fun]
        have e := ih σ ch (fun j => u (j + 1))
        rw [unitVals_shift] at e
        rw [e]
        have key : rowAct ⟨σ (letterRight i), σ (letterLeft i), u 0,
            fun e => letterLeft_ne_letterRight i (σ.injective e).symm⟩ l * unitVals u 0 =
            l (σ (letterRight i)) * unitVals u 0 - unitVals u 0 * l (σ (letterLeft i)) := by
          simp only [rowAct, adConj_apply, unitVals, Matrix.sub_mul, Matrix.mul_assoc,
            Units.inv_mul, Matrix.mul_one]
        rw [key, Matrix.mul_sub, ← Matrix.mul_assoc (diagonal _) (shear _ _ _),
          diagonal_mul_shear_sub _ (letterLeft_ne_letterRight i).symm]
        simp only [Matrix.add_mul, Matrix.mul_assoc]
        abel

variable {a a' z : Equiv.Perm (Fin n)}

/-- A row on `Fin n` acting on the left factor. -/
def DiagRow.inl (r : DiagRow (Fin n) R h) : DiagRow (Fin n ⊕ Fin n) R h :=
  ⟨Sum.inl r.c, Sum.inl r.p, r.q, fun e => r.ne (Sum.inl_injective e)⟩

/-- A row on `Fin n` acting on the right factor. -/
def DiagRow.inr (r : DiagRow (Fin n) R h) : DiagRow (Fin n ⊕ Fin n) R h :=
  ⟨Sum.inr r.c, Sum.inr r.p, r.q, fun e => r.ne (Sum.inr_injective e)⟩

/-- The rows of the chart of `F`. -/
noncomputable def ChartPoint.rowsX (p : ChartPoint R n h a a' z) : List (DiagRow (Fin n) R h) :=
  chartRows 1 (insertionWord a) (scanChoices a z) fun k => (p.unit_x k).unit

/-- The rows of the chart of `G`. -/
noncomputable def ChartPoint.rowsY (p : ChartPoint R n h a a' z) : List (DiagRow (Fin n) R h) :=
  chartRows 1 (insertionWord a') (scanChoices a' z) fun k => (p.unit_y k).unit

/-- The rows of the chart of `H`. -/
noncomputable def ChartPoint.rowsZ (p : ChartPoint R n h a a' z) : List (DiagRow (Fin n) R h) :=
  chartRows 1 (insertionWord a) (scanChoices a (Fin.revPerm * a')) fun k => (p.unit_ζ k).unit

/-- The chart of `F` has one row per parameter. -/
theorem ChartPoint.rowsX_length (p : ChartPoint R n h a a' z) :
    p.rowsX.length = paramCount a z :=
  (chartRows_length _ _ _ _).trans (omitCount_chart a z)

/-- The chart of `G` has one row per parameter. -/
theorem ChartPoint.rowsY_length (p : ChartPoint R n h a a' z) :
    p.rowsY.length = paramCount a' z :=
  (chartRows_length _ _ _ _).trans (omitCount_chart a' z)

/-- The chart of `H` has one row per parameter. -/
theorem ChartPoint.rowsZ_length (p : ChartPoint R n h a a' z) :
    p.rowsZ.length = paramCount a (Fin.revPerm * a') :=
  (chartRows_length _ _ _ _).trans (omitCount_chart a _)

/-- The row `l_{n-1-j} - Ad_{τ_j}(r_j)` of the diagonal factor. -/
noncomputable def ChartPoint.tauRow (p : ChartPoint R n h a a' z) (j : Fin n) :
    DiagRow (Fin n ⊕ Fin n) R h :=
  ⟨Sum.inl (Fin.rev j), Sum.inr j, (p.diag_τ.2 j).unit, Sum.inl_ne_inr⟩

/-- **The rows of `Γ` at a point**, indexed by the output list `Q`. -/
noncomputable def ChartPoint.rows (p : ChartPoint R n h a a' z) (i : Fin (outLen n a a' z)) :
    DiagRow (Fin n ⊕ Fin n) R h :=
  if h1 : i.val < paramCount a' z then
    (p.rowsY[paramCount a' z - 1 - i.val]'(by rw [p.rowsY_length]; omega)).inr
  else if h2 : i.val < paramCount a' z + n then p.tauRow ⟨i.val - paramCount a' z, by omega⟩
  else if h3 : i.val < paramCount a' z + n + paramCount a (Fin.revPerm * a') then
    (p.rowsZ[paramCount a' z + n + paramCount a (Fin.revPerm * a') - 1 - i.val]'(by
      rw [p.rowsZ_length]; omega)).inl
  else (p.rowsX[i.val - (paramCount a' z + n + paramCount a (Fin.revPerm * a'))]'(by
      have := i.isLt; unfold outLen at this; rw [p.rowsX_length]; omega)).inl

/-- The row at the position of `x_k` is the `k`-th row of the chart of `F`, on the left. -/
theorem ChartPoint.rows_xIdx (p : ChartPoint R n h a a' z) (k : ℕ) (hk : k < paramCount a z) :
    p.rows (xIdx k hk) = (p.rowsX[k]'(by rw [p.rowsX_length]; exact hk)).inl := by
  unfold ChartPoint.rows
  split_ifs
  all_goals first | (exfalso; simp only [xIdx] at *; omega) |
    simp only [xIdx, Nat.add_sub_cancel_left]

/-- The row at the position of `y_k` is the `k`-th row of the chart of `G`, on the right. -/
theorem ChartPoint.rows_yIdx (p : ChartPoint R n h a a' z) (k : ℕ) (hk : k < paramCount a' z) :
    p.rows (yIdx k hk) = (p.rowsY[k]'(by rw [p.rowsY_length]; exact hk)).inr := by
  unfold ChartPoint.rows
  split_ifs
  all_goals first | (exfalso; simp only [yIdx] at *; omega) |
    simp only [yIdx, show paramCount a' z - 1 - (paramCount a' z - 1 - k) = k by omega]

/-- The row at the position of `ζ_k` is the `k`-th row of the chart of `H`, on the left. -/
theorem ChartPoint.rows_zIdx (p : ChartPoint R n h a a' z) (k : ℕ)
    (hk : k < paramCount a (Fin.revPerm * a')) :
    p.rows (zIdx k hk) = (p.rowsZ[k]'(by rw [p.rowsZ_length]; exact hk)).inl := by
  unfold ChartPoint.rows
  split_ifs
  all_goals first | (exfalso; simp only [zIdx] at *; omega) |
    simp only [zIdx, show paramCount a' z + n + paramCount a
    (Fin.revPerm * a') - 1 - (paramCount a' z + n + paramCount a (Fin.revPerm * a') - 1 - k) = k
    by omega]

/-- The row at the position of `τ_j` is `l_{n-1-j} - Ad_{τ_j} r_j`. -/
theorem ChartPoint.rows_tIdx (p : ChartPoint R n h a a' z) (j : ℕ) (hj : j < n) :
    p.rows (tIdx j hj) = p.tauRow ⟨j, hj⟩ := by
  unfold ChartPoint.rows
  split_ifs
  all_goals first | (exfalso; simp only [tIdx] at *; omega) |
    simp only [tIdx, Nat.add_sub_cancel_left]

end Counting
