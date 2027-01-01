module

public import SchubertCounting.Paper.CountingPrimeRead
public import SchubertCounting.Paper.CountingPrimeSpec

/-!
# Reading the leading data at `θ = 0`

At `θ = 0` we recover the scalar substitution `U_i = 1` repeated `ℓ` times. The test requires both
`χ` and `C` to be regular at zero after cancellation, with `χ(0) ≠ 0` and `C(0) = C^{(p₀)} ⊗ I_ℓ`
for a matrix `C^{(p₀)}` over `𝕜`, checks the anchor identities and the zeros off the prescribed
classes, and discards the prime on failure.

* `Counting.outVal`: the value at `θ = 0` of the entry `((i, 0), (j, 0))` of `C_Σ(θ)`, read as
  `[θ^w] C_num / [θ^w] C_den` at the lowest degree `w` of `C_den` (cancellation is not needed);
* `Counting.OutOK`: the checks at `θ = 0` on the anchor columns `j < m` (the column of the
  anchor of the position of row `i` is `cls i`);
* `Counting.readOut`: `true` followed by the bits `C^{(p₀)}_{e, j(e)} ≠ 0` when the checks pass,
  `[false]` otherwise.

Two facts used for part (ii):
* `Counting.theta_reg`: when `χ(0) ≠ 0`, every `C_num/C_den` is
  regular at `θ = 0`, since `χ(θ) C(θ)` is a polynomial in `θ` (the product `χ(θ)C(θ)` is
  polynomial in `θ`, so `C` is regular at zero);
* `Counting.scaledNum_anchor`: on the row of an anchor `e`, the numerator in the column of `e`
  is `Δ` (the anchor identities persist as well).
-/

@[expose] public section

namespace Counting

open Matrix Polynomial

section Reg

variable {K : Type*} [Field K] {ιs ιo ιc : Type*} [Fintype ιs] [DecidableEq ιs]

/-- **`C` is regular at zero** when `χ(0) ≠ 0`: `χ(θ) C(θ)` is the coefficient of the polynomial
numerator at the order of `det H(θ)`. -/
theorem theta_reg (H : Matrix ιs ιs (LaurentSeries K[X]))
    (O : Matrix ιo ιs (LaurentSeries K[X])) (S : Matrix ιs ιc (LaurentSeries K[X])) {D : ℤ}
    {χn χd cn cd : K[X]} (hχd : χd ≠ 0) (hcd : cd ≠ 0) (hdet : (H.map toRatL).det ≠ 0)
    (hlow : ∀ j < D, ((H.map toRatL).det).coeff j = 0)
    (hD : ((H.map toRatL).det).coeff D = algebraMap _ _ χn / algebraMap _ _ χd) {u : ιo} {v : ιc}
    (hneg : ∀ i < 0, ((O.map toRatL * (H.map toRatL)⁻¹ * S.map toRatL) u v).coeff i = 0)
    (h0 : ((O.map toRatL * (H.map toRatL)⁻¹ * S.map toRatL) u v).coeff 0 =
      algebraMap _ (RatFunc K) cn / algebraMap _ _ cd)
    (hχ0 : χn.coeff χd.natTrailingDegree ≠ 0) :
    ∀ i < cd.natTrailingDegree, cn.coeff i = 0 := by
  have hχn := (theta_det_read H hχd hlow hD).2.1
  have hadjF : adjugate (H.map toRatL) = (H.map toRatL).det • (H.map toRatL)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hdet, one_smul]
  have hNF : ((O * adjugate H * S).map toRatL) u v =
      (H.map toRatL).det * (O.map toRatL * (H.map toRatL)⁻¹ * S.map toRatL) u v := by
    rw [map_obs_adj, hadjF]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hl := hahn_coeff_mul_low hlow hneg
  rw [add_zero, ← hNF] at hl
  simp only [Matrix.map_apply, lsMap_coeff] at hl
  set P := ((O * adjugate H * S) u v).coeff D
  have hQ : algebraMap K[X] (RatFunc K) P =
      algebraMap _ _ (χn * cn) / algebraMap _ _ (χd * cd) := by
    rw [hl.2, hD, h0, map_mul, map_mul, div_mul_div_comm]
  have hden : algebraMap K[X] (RatFunc K) (χd * cd) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (mul_ne_zero hχd hcd)
  have hPe : P * (χd * cd) = χn * cn := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, hQ, div_mul_cancel₀ _ hden]
  have hχn0 : χn ≠ 0 := fun h => hχ0 (by rw [h, coeff_zero])
  have htχ : χn.natTrailingDegree = χd.natTrailingDegree := by
    refine le_antisymm (natTrailingDegree_le_of_ne_zero hχ0) ?_
    by_contra hlt
    exact (trailingCoeff_ne_zero.2 hχn0) (hχn _ (lt_of_not_ge hlt))
  intro i hi
  by_cases hcn : cn = 0
  · rw [hcn, coeff_zero]
  have hP : P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hPe
    exact mul_ne_zero hχn0 hcn hPe.symm
  have ht := congrArg natTrailingDegree hPe
  rw [natTrailingDegree_mul hP (mul_ne_zero hχd hcd), natTrailingDegree_mul hχd hcd,
    natTrailingDegree_mul hχn0 hcn, htχ] at ht
  exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)

end Reg

namespace OptData

variable {k : Type*} [Field k] {r s : ℕ} {F : Type*} [Fintype F] (P : OptData k r s F)
variable {K : Type*} [Field K] [Algebra k K]

end OptData

section Anchor

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- **The anchor identities**: on the row of an anchor `e`, the scaled numerator in the column
of `e` is the scalar determinant `Δ`. -/
theorem scaledNum_anchor (hL : L.IsLabel z) (κ : Fin (numParams a a' z) → ℤ)
    (τ : LowerPos n → ℤ) {e : LowerPos n} (he : L.anchor e = e) :
    scaledNum a a' z L κ τ e (labelCol hL e) = scalarDelta a a' z L κ := by
  have hr := anchorRows_labelCol hL e
  rw [he] at hr
  have hmu : muWt a a' z L κ τ e = τ e := by
    simp [muWt, hL.row_anchor e he, he]
  have hnum : cramerNumZ a a' z L e (labelCol hL e) = anchorDetZ a a' z L := by
    have h := congrFun (congrFun (Matrix.mul_adjugate
      ((formalMatZ a a' z).submatrix (anchorRows z L) id)) (labelCol hL e)) (labelCol hL e)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    rw [anchorDetZ, ← h]
    simp only [cramerNumZ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hr]
  rw [scaledNum, hr, hmu, sub_self, hnum, scalarDelta]

end Anchor

section Spec

variable {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} [Fact (Irreducible q)] {s t ℓ : ℕ}

/-- The value at `θ = 0` of the entry `((i, 0), (j, 0))` of `C_Σ(θ) = C_num/C_den`. -/
noncomputable def outVal (hℓ : 0 < ℓ) (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X])
    (i : Fin t) (j : Fin s) : AdjoinRoot q :=
  OptData.atZeroQ (Cn (i, ⟨0, hℓ⟩) (j, ⟨0, hℓ⟩)) (Cd (i, ⟨0, hℓ⟩) (j, ⟨0, hℓ⟩))

/-- **The checks at `θ = 0`**, on the anchor columns `j < m`: every `C_num/C_den` is regular at
`θ = 0`, `χ(0) ≠ 0`, the values at `θ = 0` lie in `𝕜 = 𝔽_p`, and they vanish off the column
`cls i` of the anchor of the position of row `i`. -/
structure OutOK (hℓ : 0 < ℓ) (χn χd : (AdjoinRoot q)[X])
    (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]) (m : ℕ) (cls : Fin t → ℕ) :
    Prop where
  /-- `C_num/C_den` is regular at zero. -/
  reg : ∀ u v, ∀ i < (Cd u v).natTrailingDegree, (Cn u v).coeff i = 0
  /-- `χ(0) ≠ 0`. -/
  chi : χn.coeff χd.natTrailingDegree ≠ 0
  /-- The values at zero lie in the prime field. -/
  prime : ∀ (i : Fin t) (j : Fin s), (j : ℕ) < m →
    ∃ c : ZMod p, outVal hℓ Cn Cd i j = algebraMap (ZMod p) (AdjoinRoot q) c
  /-- The values vanish off the prescribed column. -/
  off : ∀ (i : Fin t) (j : Fin s), (j : ℕ) < m → (j : ℕ) ≠ cls i → outVal hℓ Cn Cd i j = 0

open Classical in
/-- **The reading at `θ = 0`**: `true` followed by the bits `C_{i, cls i}(0) ≠ 0` when the
checks pass, `[false]` otherwise. -/
noncomputable def readOut (χn χd : (AdjoinRoot q)[X])
    (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]) (m : ℕ) (cls : Fin t → ℕ) :
    List Bool :=
  if h : 0 < ℓ ∧ (∀ i : Fin t, cls i < s) then
    if OutOK h.1 χn χd Cn Cd m cls then
      true :: List.ofFn fun i : Fin t => decide (outVal h.1 Cn Cd i ⟨cls i, h.2 i⟩ ≠ 0)
    else [false]
  else [false]

end Spec

end Counting
