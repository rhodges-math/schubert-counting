module

public import SchubertCounting.Paper.CountingProbePairBlocksSetup
public import SchubertCounting.Paper.CountingProbePairUpdateTrunc
public import SchubertCounting.Paper.CountingOrderDigitDouble
public import SchubertCounting.Paper.CountingOrderInterpStarWeighted
public import SchubertCounting.Paper.CountingBitStepWitness

/-!
# The substitution `π ↦ π²` (step (i) of the proof of Theorem 6.12)

By (8.28), substituting `π²` for `π` replaces `A_α(S_X, S_Y)` by `A_{2α}(S_X, S_Y)`. Since
substitution commutes with inversion, the blocks of `A_{2α}(S_X, S_Y)⁻¹` are those of
`A_α(S_X, S_Y)⁻¹` with `π²` for `π`: the minimum entry order doubles, and a table with `k`
coefficients becomes a table with `2k` coefficients after inserting a zero matrix after each
stored coefficient.

* `pqBlock M r c`: the `(r, c)` block of a matrix with rows `((r, i), u)`, rows `(i, u)`.
* `minOrd_pqBlock`: its minimum entry order is `blockMinOrder M r c`.
* `pairPencil_double`: `A_{2α}(S_X, S_Y)` is `A_α(S_X, S_Y)` with `π²` for `π`.
* `PTable.double`, `isTable_double`: the table of the substituted block.
* `minOrd_eq_iff_coeff`: a matrix has minimum entry order `d` exactly when its coefficients
  below `π^d` vanish and its coefficient of `π^d` does not.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve ScalarBlocks

noncomputable section

variable {K : Type} [Field K]

section Blocks

variable {R : Type*} {t p q : ℕ}

/-- **The `(r, c)` block** of a matrix with rows `((r, i), u)` (the order of (8.28)), with rows
and columns `(i, u)`. -/
def pqBlock (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) R)
    (r c : Fin t) : Matrix (Fin p × Fin q) (Fin p × Fin q) R :=
  fun x y => M ((r, x.1), x.2) ((c, y.1), y.2)

/-- The minimum entry order of `pqBlock M r c` is `blockMinOrder M r c`. -/
theorem minOrd_pqBlock {D : Type*} [DivisionRing D]
    (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) (Laur D)) (r c : Fin t) :
    minOrd (pqBlock M r c) = blockMinOrder M r c := by
  let e : (Fin p × Fin q) ≃ ((Unit × Fin p) × Fin q) :=
    ⟨fun x => (((), x.1), x.2), fun y => (y.1.2, y.2), fun _ => rfl, fun _ => rfl⟩
  rw [minOrd, blockMinOrder]
  apply le_antisymm
  · refine Finset.le_inf fun ij _ => ?_
    exact Finset.inf_le (f := fun x : (Fin p × Fin q) × (Fin p × Fin q) =>
      ordL (pqBlock M r c x.1 x.2)) (Finset.mem_univ (e.symm ij.1, e.symm ij.2))
  · refine Finset.le_inf fun xy _ => ?_
    exact Finset.inf_le (f := fun ij : ((Unit × Fin p) × Fin q) × ((Unit × Fin p) × Fin q) =>
      ordL (invBlock M r c ij.1 ij.2)) (Finset.mem_univ (e xy.1, e xy.2))

end Blocks

section Orders

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Minimum entry order by coefficients**: `M` has minimum entry order `d` exactly when its
coefficients of `π^n`, `n < d`, vanish and its coefficient of `π^d` does not. -/
theorem minOrd_eq_iff_coeff {D : Type*} [DivisionRing D] (M : Matrix ι κ (Laur D)) (d : ℤ) :
    minOrd M = d ↔ (∀ n < d, laurCoeffMat M n = 0) ∧ laurCoeffMat M d ≠ 0 := by
  have hc (x : ι) (y : κ) (j : ℤ) :
      coeffL (((piPow (-d) : Laur D) • M) x y) j = coeffL (M x y) (j + d) := by
    rw [Matrix.smul_apply, smul_eq_mul, coeffL_piPow_mul, sub_neg_eq_add]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := scaled_of_minOrd h
    refine ⟨fun n hn => Matrix.ext fun x y => ?_, fun h0 => h2 (Matrix.ext fun x y => ?_)⟩
    · have := h1 x y (n - d) (by omega)
      rw [hc, sub_add_cancel] at this
      exact this
    · change coeffL (((piPow (-d) : Laur D) • M) x y) 0 = 0
      rw [hc, zero_add]
      exact congrFun (congrFun h0 x) y
  · rintro ⟨h1, h2⟩
    refine minOrd_eq_of_scaled (fun x y j hj => ?_) fun h0 => h2 (Matrix.ext fun x y => ?_)
    · rw [hc]
      exact congrFun (congrFun (h1 (j + d) (by omega)) x) y
    · have := congrFun (congrFun h0 x) y
      change coeffL (((piPow (-d) : Laur D) • M) x y) 0 = 0 at this
      rw [hc, zero_add] at this
      exact this

omit [Fintype ι] [Fintype κ] in
/-- Coefficients of a matrix with `π²` substituted for `π`. -/
theorem laurCoeffMat_double {D : Type*} [DivisionRing D] (M : Matrix ι κ (Laur D)) (j : ℤ) :
    laurCoeffMat (M.map orderLaurDouble) j =
      if j % 2 = 0 then laurCoeffMat M (j / 2) else 0 := by
  refine Matrix.ext fun x y => ?_
  change coeffL (orderLaurDouble (M x y)) j = _
  rw [orderLaurDouble_coeff]
  split_ifs <;> rfl

/-- **Substituting `π²` doubles the minimum entry order.** -/
theorem minOrd_double {D : Type*} [DivisionRing D] {M : Matrix ι κ (Laur D)} {d : ℤ}
    (h : minOrd M = d) : minOrd (M.map orderLaurDouble) = (2 * d : ℤ) := by
  obtain ⟨h1, h2⟩ := (minOrd_eq_iff_coeff M d).mp h
  refine (minOrd_eq_iff_coeff _ _).mpr ⟨fun n hn => ?_, ?_⟩
  · rw [laurCoeffMat_double]
    split_ifs with he
    · exact h1 _ (by omega)
    · rfl
  · rw [laurCoeffMat_double, ite_eq_left (by omega), show 2 * d / 2 = d by omega]
    exact h2

end Orders

section Double

variable {ι : Type*} [Fintype ι]

/-- **The table after substituting `π²` for `π`**: the order doubles and a zero matrix is
inserted after each stored coefficient. -/
def PTable.double (T : PTable K ι) : PTable K ι :=
  ⟨2 * T.ord, List.ofFn fun j : Fin (2 * T.coeffs.length) =>
    if j.val % 2 = 0 then T.coeff (j.val / 2) else 0⟩

/-- **Step (i) on tables**: if `T` is a table of `M` with `k` coefficients, then `T.double` is
a table of `M` with `π²` substituted for `π`, with `2k` coefficients. -/
theorem isTable_double {k : ℕ} {T : PTable K ι} {M : Matrix ι ι (Laur K)}
    (hT : IsTable k T M) : IsTable (2 * k) T.double (M.map orderLaurDouble) := by
  obtain ⟨hlen, hord, hco⟩ := hT
  refine ⟨by simp [PTable.double, hlen], minOrd_double hord, fun j hj => ?_⟩
  have hj' : j < 2 * T.coeffs.length := by omega
  change (List.ofFn fun j : Fin (2 * T.coeffs.length) =>
    if j.val % 2 = 0 then T.coeff (j.val / 2) else 0).getD j 0 = _
  have hd : T.double.ord = 2 * T.ord := rfl
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_ofFn, laurCoeffMat_double, hd]
  by_cases he : j % 2 = 0
  · rw [ite_eq_left he, ite_eq_left (by omega), hco _ (by omega)]
    congr 1
    dsimp only
    omega
  · rw [ite_eq_right he, ite_eq_right (by omega)]

end Double

section Pencil

variable {mF mG t p q : ℕ}

/-- **(8.28) with `π²` for `π`**: substituting `π²` for `π` in `A_α(S_X, S_Y)` gives
`A_{2α}(S_X, S_Y)`. -/
theorem pairPencil_double (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K)
    (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    pairPencil C (fun l => 2 * α l) SX SY = (pairPencil C α SX SY).map orderLaurDouble := by
  have hv (l : Option (Fin mF ⊕ Fin mG)) (x y : Fin t) :
      OrderPrice.valuedCoefficients C (fun l => 2 * α l) l x y =
        orderLaurDouble (OrderPrice.valuedCoefficients C α l x y) := by
    simp only [OrderPrice.valuedCoefficients, Matrix.map_apply, map_mul, sampleDouble_C,
      orderLaurDouble_piPow]
    rcases l with _ | l
    · simp
    · rfl
  have hk (x : K) : orderLaurDouble (algebraMap K (Laur K) x) = algebraMap K (Laur K) x :=
    sampleDouble_C x
  refine Matrix.ext fun a b => ?_
  simp only [pairPencil, tensMat, fixedXPencil, fixedXCoeffs, Matrix.submatrix_apply,
    Matrix.map_apply, map_sum, map_mul, hk]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rcases l with _ | l
  · simp only [passiveXCoeffs, Matrix.of_apply, map_sum, map_mul, sampleDouble_C, hv]
  · simp only [passiveXCoeffs, Matrix.of_apply, hv]
    split_ifs <;> simp

/-- **Substitution commutes with inversion**: for an invertible matrix `M` over `K((π))`, the
inverse of `M` with `π²` for `π` is `M⁻¹` with `π²` for `π`. -/
theorem inverse_map_double {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Laur K)}
    (hM : IsUnit M) :
    Ring.inverse (M.map orderLaurDouble) = (Ring.inverse M).map orderLaurDouble := by
  rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse]
  refine Matrix.inv_eq_left_inv ?_
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM), map_one]

/-- An invertible matrix stays invertible after substituting `π²` for `π`. -/
theorem isUnit_map_double {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Laur K)}
    (hM : IsUnit M) : IsUnit (M.map orderLaurDouble) :=
  hM.map (orderLaurDouble (D := K)).mapMatrix

/-- **Step (i) for a block**: the `(r, c)` block of `A_{2α}(S_X, S_Y)⁻¹` is the `(r, c)` block of
`A_α(S_X, S_Y)⁻¹` with `π²` for `π`. -/
theorem pqBlock_double (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K)
    (SY : Fin mG → Matrix (Fin q) (Fin q) K) (hP : IsUnit (pairPencil C α SX SY))
    (r c : Fin t) :
    pqBlock (Ring.inverse (pairPencil C (fun l => 2 * α l) SX SY)) r c =
      (pqBlock (Ring.inverse (pairPencil C α SX SY)) r c).map orderLaurDouble := by
  rw [pairPencil_double, inverse_map_double hP]
  rfl

end Pencil

end

end Counting.ProbePair
