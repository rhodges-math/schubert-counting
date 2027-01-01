module

public import SchubertCounting.Paper.CountingPerturbTraceFixed
public import SchubertCounting.Paper.CountingPerturbThirdFlagHpre
public import SchubertCounting.Paper.CountingPerturbLink
public import SchubertCounting.Paper.CountingPerturbCompareRead

/-! # The pair of fixed flags along the family `g(b)`

Along the family `g(b) = ∑_j L_j ⊗ (I_h + b_j)` the flags `F = X(x) P_z` and `G = Y(y) P_z` are
fixed. Each `L_j` lies in the linear space of (2.10):
`L_j = X S_j Y⁻¹` with `S_j ∈ 𝒮` (`famCoef_eq`). Hence for any blocks `B_j` the target
`∑_j L_j ⊗ B_j` (`blkSum`) satisfies `g G = F β` with `β = ∑_j P_z⁻¹ S_j P_z ⊗ B_j` (`blkSum_pair`),
and `β ∈ B⁺` once the `B_j` have constant term `I_h` (`blkSum_borel`). The family `g(b)` and
its scaling `b ↦ λ b` are of this form (`scaledTarget_eq_blkSum` in `CountingPerturbTraceRep`).
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

section Scalar

variable {K : Type*} [Field K] [Algebra ℂ K]

variable (a a' z) in
/-- The scalar matrix `L_f` of the family `g(b)`: the entries `G_{ef}(q) t_f` at the lower
positions. -/
noncomputable def famCoef (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (f : AllowedPos z) : Matrix (Fin n) (Fin n) K :=
  fun r c => if hrc : c ≤ r then graphEntry a a' z L q (LowerPos.mk r c hrc) f * t f else 0

variable (a a' z) in
/-- The element `S_f = ∑_g (M_J(q)⁻¹)_{gf} t_f E_g` of the space `𝒮` of (2.10). -/
noncomputable def famSpace (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (f : AllowedPos z) : AllowedPos z → K := fun g =>
  MvPolynomial.aeval q (adjugate (anchorMat a a' z L) g f) /
    MvPolynomial.aeval q (anchorDet a a' z L) * t f

/-- **Each `L_f` lies in the space (2.10)**: `L_f = X S_f Y⁻¹` with `S_f ∈ 𝒮`. -/
theorem famCoef_eq (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (L : Label n (numParams a a' z))
    (q : Fin (numParams a a' z) → K) (t : AllowedPos z → K) (f : AllowedPos z) :
    famCoef a a' z L q t f = shearX a z (xPart (paramCount a z) q) *
      spaceElem (famSpace a a' z L q t f) * shearXInv a' z (yPart (paramCount a z) q) := by
  ext r c
  by_cases hrc : c ≤ r
  · have e := mul_spaceElem_mul_eq (shearX a z (xPart (paramCount a z) q))
      (shearXInv a' z (yPart (paramCount a z) q)) (famSpace a a' z L q t f)
      (LowerPos.mk r c hrc)
    refine Eq.trans ?_ e.symm
    simp only [famCoef, hrc, ↓reduceDIte, Matrix.mulVec, dotProduct, graphEntry, aeval_cramerNum,
      Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [famSpace, paramMatrix]
    ring
  · have hlt : r < c := lt_of_not_ge hrc
    simp only [famCoef, hrc, ↓reduceDIte]
    exact (lower_mul (lower_mul (isLowerUni_shearX hz _).1 (spaceElem_lower _))
      (isLowerUni_shearXInv hz' _).1 r c hlt).symm

/-- The target of the center is `∑_f L_f`. -/
theorem centerTarget_eq_sum (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (r c : Fin n) :
    centerTarget a a' z L q t r c = ∑ f, famCoef a a' z L q t f r c := by
  by_cases hrc : c ≤ r
  · simp only [centerTarget, famCoef, hrc, ↓reduceDIte, centerEntry]
  · simp only [centerTarget, famCoef, hrc, ↓reduceDIte, Finset.sum_const_zero]

/-- The diagonal of `P_z⁻¹ S_f P_z` is that of `L_f`, permuted. -/
theorem famSpace_diag (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') (L : Label n (numParams a a' z))
    (q : Fin (numParams a a' z) → K) (t : AllowedPos z → K) (f : AllowedPos z) (k : Fin n) :
    (permBlock z⁻¹ * spaceElem (famSpace a a' z L q t f) * permBlock z :
      Matrix (Fin n) (Fin n) K) k k =
      famCoef a a' z L q t f (z k) (z k) := by
  have hX := isLowerUni_shearX hz (xPart (paramCount a z) q)
  have hY := isLowerUni_shearXInv hz' (yPart (paramCount a z) q)
  rw [famCoef_eq hz hz', lower_mul_diag (lower_mul hX.1 (spaceElem_lower _)) hY.1,
    lower_mul_diag hX.1 (spaceElem_lower _), hX.2, hY.2, one_mul, mul_one, mul_permBlock_apply,
    permBlock_mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm]

omit [Algebra ℂ K] in
/-- `P_z⁻¹ S P_z` is upper triangular for `S ∈ 𝒮`. -/
theorem isUpper_conj_spaceElem (s : AllowedPos z → K) :
    IsUpper (permBlock z⁻¹ * spaceElem s * permBlock z) := fun i j hji => by
  rw [mul_permBlock_apply, permBlock_mul_apply]
  simpa [Equiv.Perm.inv_def] using spaceElem_perm_upper s i j hji

end Scalar

section Blocks

variable {K σ : Type*} [Field K] {h : ℕ}

local notation "Blk" => Matrix (Fin h) (Fin h) (MvPowerSeries σ K)

/-- Scalar blocks commute with every block. -/
theorem scalarBlk_mul_comm (x : K) (B : Blk) : scalarBlk x * B = B * scalarBlk x := by
  simp only [scalarBlk, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Repeating in scalar blocks is multiplicative. -/
theorem map_scalarBlk_mul (A C' : Matrix (Fin n) (Fin n) K) :
    (A * C').map (scalarBlk (h := h) (σ := σ)) = A.map scalarBlk * C'.map scalarBlk := by
  have e : (scalarBlk (h := h) (σ := σ) : K → Blk) = scalarBlkHom K σ h :=
    funext fun x => (scalarBlkHom_apply x).symm
  rw [e]
  exact Matrix.map_mul

variable {ι : Type*} [Fintype ι]

/-- **The target `∑_f L_f ⊗ B_f`** for scalar matrices `L_f` and blocks `B_f`. -/
noncomputable def blkSum (Lf : ι → Matrix (Fin n) (Fin n) K) (B : ι → Blk) :
    Matrix (Fin n) (Fin n) Blk :=
  ∑ f, (Lf f).map scalarBlk * Matrix.diagonal fun _ => B f

/-- The entries of `∑_f L_f ⊗ B_f`. -/
theorem blkSum_apply (Lf : ι → Matrix (Fin n) (Fin n) K) (B : ι → Blk) (r c : Fin n) :
    blkSum Lf B r c = ∑ f, (C (Lf f r c) : MvPowerSeries σ K) • B f := by
  simp only [blkSum, Matrix.sum_apply, Matrix.mul_diagonal, Matrix.map_apply, scalarBlk,
    smul_mul_assoc, one_mul]

/-- A constant block diagonal commutes past repeated scalar matrices: `A D C' = (A C') D`. -/
theorem map_mul_diag_mul (A C' : Matrix (Fin n) (Fin n) K) (B : Blk) :
    A.map scalarBlk * (Matrix.diagonal fun _ => B) * C'.map scalarBlk =
      (A * C').map scalarBlk * Matrix.diagonal fun _ => B := by
  have hc : (Matrix.diagonal fun _ => B) * C'.map scalarBlk =
      C'.map scalarBlk * Matrix.diagonal fun _ => B := by
    ext r c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, scalarBlk_mul_comm]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, map_scalarBlk_mul]

/-- **`g G = F β`** for `g = ∑_f (X S_f Y⁻¹) ⊗ B_f`, `G = Y P`, `F = X P`, with
`β = ∑_f P⁻¹ S_f P ⊗ B_f`. -/
theorem blkSum_pair {X Yi Y : Matrix (Fin n) (Fin n) K} (P : Equiv.Perm (Fin n))
    (S : ι → Matrix (Fin n) (Fin n) K) (hYi : Yi * Y = 1) (B : ι → Blk) :
    blkSum (fun f => X * S f * Yi) B * (Y * permBlock P).map scalarBlk =
      (X * permBlock P).map scalarBlk * blkSum (fun f => permBlock P⁻¹ * S f * permBlock P) B := by
  have hP : (permBlock P * permBlock P⁻¹ : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [permBlock_mul, mul_inv_cancel, permBlock_one]
  simp only [blkSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hm : ∀ (A A' : Matrix (Fin n) (Fin n) K) (D : Matrix (Fin n) (Fin n) Blk),
      A.map scalarBlk * (A'.map scalarBlk * D) = (A * A').map scalarBlk * D := fun A A' D => by
    rw [map_scalarBlk_mul, Matrix.mul_assoc]
  rw [map_mul_diag_mul, hm]
  congr 2
  calc X * S f * Yi * (Y * permBlock P) = X * S f * (Yi * Y) * permBlock P := by
        simp only [Matrix.mul_assoc]
    _ = X * permBlock P * (permBlock P⁻¹ * S f * permBlock P) := by
        rw [hYi, Matrix.mul_one]
        calc X * S f * permBlock P = X * (permBlock P * permBlock P⁻¹) * S f * permBlock P := by
              rw [hP, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]

/-- **`β ∈ B⁺`**: the `P⁻¹ S_f P` are upper triangular, the `B_f` have constant term `I_h`, and
the diagonal of `∑_f P⁻¹ S_f P` is nonzero. -/
theorem blkSum_borel (Sc : ι → Matrix (Fin n) (Fin n) K) (hS : ∀ f, IsUpper (Sc f))
    (B : ι → Blk) (hB0 : ∀ f, (B f).map constantCoeff = 1) (hd : ∀ k, ∑ f, Sc f k k ≠ 0) :
    InUpperBorel (blkSum Sc B) := by
  refine ⟨fun r c hcr => ?_, fun k => ?_⟩
  · rw [blkSum_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [hS f r c hcr, map_zero, zero_smul]
  · refine isUnit_blk_of_map_const ?_
    have e : (blkSum Sc B k k).map constantCoeff =
        (∑ f, Sc f k k) • (1 : Matrix (Fin h) (Fin h) K) := by
      ext i j
      have := fun f => congrFun (congrFun (hB0 f) i) j
      simp only [Matrix.map_apply] at this
      simp only [blkSum_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, constantCoeff_C, this, Finset.sum_mul]
    rw [e, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.2 (pow_ne_zero _ (hd k))

end Blocks

section Family

variable {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ}

end Family

end Counting
