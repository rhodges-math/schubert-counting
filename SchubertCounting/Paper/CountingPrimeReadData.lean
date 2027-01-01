module

public import SchubertCounting.Paper.CountingPrimeRead
public import SchubertCounting.Paper.CountingPrimeDataNum

/-!
# Reading `Δ` and the numerators mod `p` from the leading data at one prime

`primeData_read`: for the data `primeData` at one prime over `𝔽_p`, from the output of the
leading-data test (`OptData.lead_read`, with `χ(0) ≠ 0` and `C_num/C_den` regular at `θ = 0`),
the reduction `Δ mod p` of the scalar determinant has order exactly `d`, every scaled numerator
`𝒩_{ef} mod p` vanishes below `d`, and its coefficient at `d` is `[π^d](Δ mod p) · C(0)_{e f}`
in `K`, `C(0)` read in the anchor column of `f` (index `.inl`).
-/

@[expose] public section

namespace Counting

open Matrix HahnSeries Polynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} (L : Label n (numParams a a' z))
  {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- Multiplying by `π^c` shifts the coefficients by `c`. -/
theorem coeff_single_one_mul (c : ℤ) (x : LaurentSeries K) (j : ℤ) :
    (single c (1 : K) * x).coeff j = x.coeff (j - c) := by
  have h := coeff_single_mul_add (r := (1 : K)) (x := x) (a := j - c) (b := c)
  rwa [sub_add_cancel, one_mul] at h

variable (κ : Fin (numParams a a' z) → ℤ)

/-- The coefficients of `Δ(π^κ)` are the reductions of `scalarDelta`. -/
theorem det_labelSq_coeff (j : ℤ) :
    (labelSq a a' z L fun i => single (κ i) (1 : K)).det.coeff j =
      algebraMap (ZMod p) K (redMod p (scalarDelta a a' z L κ) j) := by
  rw [det_labelSq_single, scalarDelta, ← eval_coeff_redMod, sub_zero]

variable {s m t : ℕ} (eS : PrimeVar a' z ≃ Fin s) (eF : PrimeInc a' z ≃ Fin m)
  (eO : LowerPos n ≃ Fin t) (τ : LowerPos n → ℤ) (gs : ℤ)

/-- The scalar observations as a reindexed product with a diagonal. -/
theorem primeData_scalarObs' :
    (primeData L (ZMod p) eS eF κ τ gs).scalarObs K (primeObs (ZMod p) eS eO)
        (fun i => primeObsExp a a' z L κ τ (eO.symm i)) =
      (diagonal (fun e => single (primeObsExp a a' z L κ τ e) (1 : K)) *
        labelObs a a' z fun i => single (κ i) (1 : K)).submatrix eO.symm eS.symm := by
  rw [primeData_scalarObs]
  ext i j : 1
  simp [diagonal_mul]

/-- **The scalar numerators of the data at one prime** at the anchor column `f`:
`π^{τ_j - cost μ_e}` times the Cramer numerator `D_{ef}` at `π^κ`. -/
theorem primeData_num_coeff
    (hdet : (labelSq a a' z L fun i => single (κ i) (1 : K)).det ≠ 0) (e : LowerPos n)
    (f : AllowedPos z) (j : ℤ) :
    (((primeData L (ZMod p) eS eF κ τ gs).scalarObs K (primeObs (ZMod p) eS eO)
        (fun i => primeObsExp a a' z L κ τ (eO.symm i)) *
      adjugate ((primeData L (ZMod p) eS eF κ τ gs).scalarSq K) *
      (primeData L (ZMod p) eS eF κ τ gs).scalarSigma K) (eO e)
        (eS (.inl ((allowedEquiv a' z).symm f)))).coeff j =
      algebraMap (ZMod p) K (redMod p (scaledNum a a' z L κ τ e f) j) := by
  rw [primeData_scalarObs', primeData_scalarSq, primeData_scalarSigma,
    adjugate_submatrix_equiv_self, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_diagonal, Matrix.mul_assoc,
    diagonal_mul, labelNum_eval a a' z L _ hdet, Equiv.apply_symm_apply, primeSigma,
    Equiv.apply_symm_apply, mul_assoc, mul_comm _ (HahnSeries.single _ _), ← mul_assoc,
    single_mul_single, one_mul, coeff_single_one_mul, scaledNum, ← eval_coeff_redMod, primeObsExp]
  congr 1
  ring

/-- **Soundness of the test at one prime**: reading `Δ mod p` and `𝒩 mod p` from the leading data.
-/
theorem primeData_read {ℓ : ℕ} (hℓ : 0 < ℓ) (Z : Fin (paramCount a z) → Matrix (Fin ℓ) (Fin ℓ) K)
    {χn χd : K[X]} (hχd : χd ≠ 0) {Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → K[X]}
    (hCd : ∀ u v, Cd u v ≠ 0) {d : ℤ}
    (hdet : ((primeData L (ZMod p) eS eF κ τ gs).thetaPencil Z).det ≠ 0)
    (hord : ((primeData L (ZMod p) eS eF κ τ gs).thetaPencil Z).det.order = ℓ * d)
    (hD : ((primeData L (ZMod p) eS eF κ τ gs).thetaPencil Z).det.coeff (ℓ * d) =
      algebraMap _ (RatFunc K) χn / algebraMap _ (RatFunc K) χd)
    (hneg : ∀ u v, ∀ i < 0, (((primeData L (ZMod p) eS eF κ τ gs).thetaObs
        (primeObs (ZMod p) eS eO) (fun i => primeObsExp a a' z L κ τ (eO.symm i)) Z *
        ((primeData L (ZMod p) eS eF κ τ gs).thetaPencil Z)⁻¹ *
        (primeData L (ZMod p) eS eF κ τ gs).thetaSigma (K := K) (ℓ := ℓ)) u v).coeff i = 0)
    (h0 : ∀ u v, (((primeData L (ZMod p) eS eF κ τ gs).thetaObs
        (primeObs (ZMod p) eS eO) (fun i => primeObsExp a a' z L κ τ (eO.symm i)) Z *
        ((primeData L (ZMod p) eS eF κ τ gs).thetaPencil Z)⁻¹ *
        (primeData L (ZMod p) eS eF κ τ gs).thetaSigma (K := K) (ℓ := ℓ)) u v).coeff 0 =
        algebraMap _ (RatFunc K) (Cn u v) / algebraMap _ (RatFunc K) (Cd u v))
    (hreg : ∀ u v, ∀ i < (Cd u v).natTrailingDegree, (Cn u v).coeff i = 0)
    (hχ0 : χn.coeff χd.natTrailingDegree ≠ 0) :
    IsLowOrd (redMod p (scalarDelta a a' z L κ)) d ∧ ∀ e f,
      (∀ j < d, redMod p (scaledNum a a' z L κ τ e f) j = 0) ∧
      algebraMap (ZMod p) K (redMod p (scaledNum a a' z L κ τ e f) d) =
        algebraMap (ZMod p) K (redMod p (scalarDelta a a' z L κ) d) *
          OptData.atZeroQ (Cn (eO e, ⟨0, hℓ⟩) (eS (.inl ((allowedEquiv a' z).symm f)), ⟨0, hℓ⟩))
            (Cd (eO e, ⟨0, hℓ⟩) (eS (.inl ((allowedEquiv a' z).symm f)), ⟨0, hℓ⟩)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (primeData L (ZMod p) eS eF κ τ gs).lead_read
    (primeObs (ZMod p) eS eO) (fun i => primeObsExp a a' z L κ τ (eO.symm i)) hℓ Z hχd hCd hdet
    hord hD hneg h0 hreg hχ0
  have hinj := (algebraMap (ZMod p) K).injective
  have hdetE : ((primeData L (ZMod p) eS eF κ τ gs).scalarSq K).det =
      (labelSq a a' z L fun i => single (κ i) (1 : K)).det := by
    rw [primeData_scalarSq, det_submatrix_equiv_self]
  rw [hdetE] at h1 h2 h3
  simp only [det_labelSq_coeff (p := p) L κ] at h2 h3
  refine ⟨⟨fun h => h3 (by rw [h, map_zero]), fun j hj => hinj (by rw [h2 j hj, map_zero])⟩,
    fun e f => ?_⟩
  obtain ⟨h5, h6⟩ := h4 (eO e) (eS (.inl ((allowedEquiv a' z).symm f)))
  rw [hdetE, det_labelSq_coeff (p := p), primeData_num_coeff L κ eS eF eO τ gs h1] at h6
  refine ⟨fun j hj => hinj ?_, h6⟩
  have := h5 j hj
  rw [primeData_num_coeff L κ eS eF eO τ gs h1] at this
  rw [this, map_zero]

end Counting
