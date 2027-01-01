module

public import SchubertCounting.Paper.CountingDifferentialThirdAdj

/-!
# The alternating part on `ζ` (the differential identity, the third flag)

For `φ, ψ` supported on the `ζ`-positions of `Q`, the alternating parts of `D R_g D*` and `𝒦` agree
(`IsDiff.form_alt_third`). The representatives `η` of `IsDiff.rep_third` are pulled back from the
flag `g E• = U P_{w₀} E•`, so the tensor of `g` is that of `U` on `(μ U)_< U⁻¹`
(`btr_altForm_transfer`), which equals the tensor of `U` on `μ` (`btr_altForm_shift`). By the
translation formula `θ π_g θ* = π_{gF} - g_* π_F (g_*)*` for `U H = F c⁻¹` this is the tensor of `F`
minus the transport of the tensor of `H` (`btr_altForm_third`); the one-chart formula evaluates
both, the first on vanishing pullbacks.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- **The translation formula for `U H = F c⁻¹`**: with `gC gC⁻¹ = 1` and `U gC = gA c⁻¹`, the
tensor of `U` on covectors `μ, μ'` is the tensor at `F` minus the transport of the tensor at `H`. -/
theorem btr_altForm_third {U gA gC gCi ci : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hgC : gC * gCi = 1) (hUgC : U * gC = gA * ci)
    (μ' μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    btr (μ' * altForm U μ) =
      btr ((ci * gCi * μ') * (rzero (gA * (ci * gCi * μ)) * gA)) -
        btr ((gCi * μ' * U) * (rzero (gC * (gCi * μ * U)) * gC)) := by
  have hf := altForm_mul_flag U gC (gCi * μ)
  rw [← Matrix.mul_assoc gC gCi μ, hgC, Matrix.one_mul, hUgC] at hf
  have e1 : btr (μ' * altForm U μ) = btr ((gCi * μ') * (altForm U μ * gC)) := by
    conv_lhs => rw [← Matrix.one_mul μ', ← hgC]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, btr_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : btr (gCi * μ' * (rzero (gA * ci * (gCi * μ)) * (gA * ci))) =
      btr ((ci * gCi * μ') * (rzero (gA * (ci * gCi * μ)) * gA)) := by
    rw [show gCi * μ' * (rzero (gA * ci * (gCi * μ)) * (gA * ci)) =
      (gCi * μ' * rzero (gA * (ci * gCi * μ)) * gA) * ci by simp only [Matrix.mul_assoc],
      btr_mul_comm]
    simp only [Matrix.mul_assoc]
  have e3 : btr (gCi * μ' * (U * (rzero (gC * (gCi * μ * U)) * gC))) =
      btr ((gCi * μ' * U) * (rzero (gC * (gCi * μ * U)) * gC)) := by
    simp only [Matrix.mul_assoc]
  rw [e1, hf, Matrix.mul_sub, btr_sub, e2, e3]

namespace IsDiff

section Field

variable {K : Type*} [Field K] {p : ChartPoint K n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}

/-- **The alternating part on `ζ`** (the differential identity, the third flag; `z ≤ a`,
`v = w₀ a' ≤ a`): for `φ, ψ` supported on `ζ`, the alternating parts of `D R_g D*` and `𝒦`
agree. -/
theorem form_alt_third (hD : IsDiff p D) (hupper : UpperTangentIso p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzC : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a)
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}
    (hφ : SupportedOn IsZPos φ) (hψ : SupportedOn IsZPos ψ) :
    hD.form φ ψ - hD.form ψ φ = lpair φ (kForm p.rows ψ) - lpair ψ (kForm p.rows φ) := by
  obtain ⟨gAi, h1, h2⟩ := factorProd_exists_inv (insertionWord a) (scanChoices a z) p.x
  have hAi : gAi * p.gA = 1 := h1
  have hAi' : p.gA * gAi = 1 := h2
  obtain ⟨Ui, hUi, hUiU, hUUi⟩ := p.upper_U.inUpperBorel.exists_inv
  obtain ⟨Vi, hVi, -, hVVi⟩ := p.upper_V.inUpperBorel.exists_inv
  obtain ⟨τi, hτid, hττi, -⟩ := p.diag_τ.exists_inv
  obtain ⟨ci, hci, hcic, hcci⟩ := p.borel_c.exists_inv
  obtain ⟨μφ, hμφ, hsφ⟩ := exists_upperRep p hupper φ hAi
  obtain ⟨μψ, hμψ, hsψ⟩ := exists_upperRep p hupper ψ hAi
  have rφ := hD.rep_third hupper hφ hμφ hUi.1 hUiU hUUi hVi.1 hVVi hτid hττi
  have rψ := hD.rep_third hupper hψ hμψ hUi.1 hUiU hUUi hVi.1 hVVi hτid hττi
  set P : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) := permBlock Fin.revPerm with hPdef
  have hPP : P * P = 1 := permBlock_rev_mul_self
  set ηφ := Vi * τi * P * projLt (μφ * p.U) * Ui
  set ηψ := Vi * τi * P * projLt (μψ * p.U) * Ui
  rw [← hD.form_eq rφ rψ, ← hD.form_eq rψ rφ, kForm_alt_third p hφ hψ, btr_mul_comm ηψ,
    btr_targetForm_mul, ← btr_sub, ← Matrix.mul_sub, targetForm_sub_targetAdj]
  -- the flag `g E• = U P_{w₀} E•`
  have hτu : IsUpper p.τ := isUpper_of_diag p.diag_τ.1
  have eT : ∀ μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      p.T * (Vi * τi * P * projLt (μ * p.U) * Ui) = p.U * (projLt (μ * p.U) * Ui) := by
    intro μ
    have h1 : ∀ X, p.V * (Vi * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hVVi, Matrix.one_mul]
    have h3 : ∀ X, p.τ * (τi * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hττi, Matrix.one_mul]
    have h4 : ∀ X, P * (P * X) = X := fun X => by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    rw [p.factor, ← hPdef]
    simp only [Matrix.mul_assoc, h1, h3, h4]
  have hηT : ∀ μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      IsStrictUpperTri (Vi * τi * P * projLt (μ * p.U) * Ui * p.T) := by
    intro μ
    have h2 : ∀ X, Ui * (p.U * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hUiU, Matrix.one_mul]
    rw [show Vi * τi * P * projLt (μ * p.U) * Ui * p.T =
        (Vi * τi) * (P * projLt (μ * p.U) * P) * (p.τ * p.V) by
      rw [p.factor, ← hPdef]; simp only [Matrix.mul_assoc, h2]]
    exact ((hVi.1.mul (isUpper_of_diag hτid)).mul_strict
      (IsStrictLowerTri.rev_conj (isStrictLowerTri_projLt _))).mul_upper
      (hτu.mul p.upper_V.1)
  have hν : ∀ μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      IsStrictLowerTri (projLt (μ * p.U) * Ui * p.U) := fun μ => by
    rw [Matrix.mul_assoc, hUiU, Matrix.mul_one]; exact isStrictLowerTri_projLt _
  have hUiuni : IsUpperUni Ui := p.upper_U.of_mul_eq_one hUi.1 hUiU
  rw [btr_altForm_transfer (eT μψ) (eT μφ) (hηT μψ) (hηT μφ) (hν μψ) (hν μφ),
    btr_altForm_shift p.upper_U hUiuni hUiU hUUi (upperRep_diag hupper hμψ)
      (upperRep_diag hupper hμφ)]
  -- The translation formula for `U H = F c⁻¹`
  have hgA : p.gA = p.U * p.gC * p.c := p.third
  have hUgC : p.U * p.gC = p.gA * ci := by
    rw [hgA, Matrix.mul_assoc _ p.c, hcci, Matrix.mul_one]
  have hgCc : p.gC * p.c = Ui * p.gA := by
    rw [hgA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ui, hUiU, Matrix.one_mul]
  have hgC : p.gC * (p.c * gAi * p.U) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgCc, Matrix.mul_assoc Ui, hAi', Matrix.mul_one,
      hUiU]
  have hcg : ci * (p.c * gAi * p.U) = gAi * p.U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcic, Matrix.one_mul]
  rw [btr_altForm_third hgC hUgC μφ μψ, hcg]
  -- The one-chart formula on the chart of `F`
  set uA : ℕ → (Matrix (Fin h) (Fin h) K)ˣ := fun k => (p.unit_x k).unit
  have huA : unitVals uA = p.x := funext fun k => (p.unit_x k).unit_spec
  have hgAc : shearX a z (unitVals uA) * permBlock z = p.gA := by
    rw [← chartMatrix_eq hzA, huA]
  have hA := oneChart hzA uA (gAi * p.U * μψ) (gAi * p.U * μφ) (by rw [hgAc]; exact hsψ)
    (by rw [hgAc]; exact hsφ)
  rw [hgAc, huA] at hA
  -- The one-chart formula on the chart of `H`
  set uC : ℕ → (Matrix (Fin h) (Fin h) K)ˣ := fun k => (p.unit_ζ k).unit
  have huC : unitVals uC = p.ζ := funext fun k => (p.unit_ζ k).unit_spec
  have hgCh : shearX a (Fin.revPerm * a') (unitVals uC) * permBlock (Fin.revPerm * a') = p.gC := by
    rw [← chartMatrix_eq hzC, huC]
  have kC : ∀ μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      IsStrictUpperTri (gAi * p.U * μ * p.gA) →
      IsStrictUpperTri (p.c * gAi * p.U * μ * p.U *
        (shearX a (Fin.revPerm * a') (unitVals uC) * permBlock (Fin.revPerm * a'))) := by
    intro μ hs
    rw [hgCh, show p.c * gAi * p.U * μ * p.U * p.gC = p.c * (gAi * p.U * μ * p.gA) * ci by
      simp only [Matrix.mul_assoc, hUgC]]
    exact (p.borel_c.1.mul_strict hs).mul_upper hci.1
  have hC := oneChart hzC uC _ _ (kC μψ hsψ) (kC μφ hsφ)
  rw [hgCh, huC] at hC
  rw [hA, hC]
  change piForm p.rowsX _ _ - piForm p.rowsZ _ _ = _
  have lA : ∀ k, k < p.rowsX.length → k < paramCount a z := fun k hk => by
    rwa [p.rowsX_length] at hk
  have lC : ∀ k, k < p.rowsZ.length → k < paramCount a (Fin.revPerm * a') := fun k hk => by
    rwa [p.rowsZ_length] at hk
  have cF := fun {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K} {μ} hμ hs =>
    chartPull_third_F (ψ := ψ) (μ := μ) hupper hμ hAi' hs
  have cH := fun {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K} {μ} hμ hs =>
    chartPull_third_H (ψ := ψ) (μ := μ) hupper hμ hAi' hs hUi.1 hUiU hci.1 hcci
  rw [piForm_congr p.rowsX (ψ' := fun _ => 0) (ψ := fun _ => 0)
      (fun k hk => cF hμφ hsφ k (lA k hk)) (fun k hk => cF hμψ hsψ k (lA k hk)),
    piForm_congr p.rowsZ (ψ' := fun k => -outZ φ k) (ψ := fun k => -outZ ψ k)
      (fun k hk => cH hμφ hsφ k (lC k hk)) (fun k hk => cH hμψ hsψ k (lC k hk)),
    piForm_neg_neg, piForm_eq_sum p.rowsX]
  simp [piTerm]

end Field

end IsDiff

end Counting
