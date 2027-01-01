module

public import SchubertCounting.Paper.CountingDifferentialThirdRep
public import SchubertCounting.Paper.CountingDifferentialThirdAlg

/-!
# The representative and the chart pullbacks on `ζ` (the differential identity, the third flag)

From the upper-side representative `μ` of a covector `ψ` supported on `ζ`, the matrix
`η = V⁻¹ τ⁻¹ P_{w₀} (μ U)_< U⁻¹` represents `D* ψ` (`IsDiff.rep_third`). The chart pullbacks of
`μ` are `0` on the chart of `F` and `-ψ_ζ` on the chart of `H` (`chartPull_third_F`,
`chartPull_third_H`), because chart variations are upper orbit tangents (`chartDiff_upper`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- Against a strictly upper matrix only the strictly lower part counts. -/
theorem btr_projLt_mul {M S : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hS : IsStrictUpperTri S) : btr (projLt M * S) = btr (M * S) := by
  rw [btr_mul, btr_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [projLt_apply]
  split_ifs with hki
  · rfl
  · rw [hS k i (not_lt.mp hki), Matrix.mul_zero, Matrix.mul_zero]

/-- Conjugation by `P_{w₀}` turns strictly lower matrices into strictly upper ones. -/
theorem IsStrictLowerTri.rev_conj {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsStrictLowerTri M) :
    IsStrictUpperTri (permBlock Fin.revPerm * M * permBlock Fin.revPerm) := fun r c hcr => by
  rw [permBlock_mul_mul_permBlock_apply]
  exact hM _ _ (by simpa [Fin.rev_le_rev] using hcr)

namespace IsDiff

variable {p : ChartPoint R n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}

/-- **The representative on `ζ`**: `η = V⁻¹ τ⁻¹ P_{w₀} (μ U)_< U⁻¹` represents `D* ψ`. -/
theorem rep_third (hD : IsDiff p D) (hupper : UpperTangentIso p)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hψ : SupportedOn IsZPos ψ)
    {μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hμ : ∀ N, IsUpper N → btr (μ * (N * p.U)) = zPull p hupper ψ N)
    {Ui Vi τi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hUi : IsUpper Ui)
    (hUiU : Ui * p.U = 1) (hUUi : p.U * Ui = 1) (hVi : IsUpper Vi) (hVVi : p.V * Vi = 1)
    (hτid : ∀ r c : Fin n, r ≠ c → τi r c = 0) (hττi : p.τ * τi = 1) :
    RepresentsAdj D (Vi * τi * permBlock Fin.revPerm * projLt (μ * p.U) * Ui) ψ := by
  intro δT hl
  have hlin := hD.tangent δT hl
  obtain ⟨δb, δU, δV, δc, -, hU, hV, -, -, -, eF⟩ := hD.tangent δT hl
  set P : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := permBlock Fin.revPerm with hPdef
  set Λ := projLt (μ * p.U)
  set d := p.dTau (D δT)
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have h1 : ∀ X, p.V * (Vi * X) = X := fun X => by rw [← Matrix.mul_assoc, hVVi, Matrix.one_mul]
  have h2 : ∀ X, Ui * (p.U * X) = X := fun X => by rw [← Matrix.mul_assoc, hUiU, Matrix.one_mul]
  have h3 : ∀ X, p.τ * (τi * X) = X := fun X => by rw [← Matrix.mul_assoc, hττi, Matrix.one_mul]
  have e1 : btr (Vi * τi * P * Λ * Ui * δT) =
      btr (Λ * (Ui * δU)) + btr (Λ * (P * (d * τi) * P)) +
        btr (Λ * (P * (p.τ * (δV * Vi) * τi) * P)) := by
    rw [show Vi * τi * P * Λ * Ui * δT = (Vi * τi * P) * (Λ * (Ui * δT)) by
      simp only [Matrix.mul_assoc], btr_mul_comm, eF]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h1, h2, h3, hPP,
      Matrix.mul_one, btr_add]
  have hτu : IsUpper p.τ := isUpper_of_diag p.diag_τ.1
  have hΛ : IsStrictLowerTri Λ := isStrictLowerTri_projLt _
  have hdiag : ∀ r c : Fin n, r ≠ c → (P * (d * τi) * P) r c = 0 := fun r c hrc => by
    rw [hPdef, permBlock_mul_mul_permBlock_apply, Matrix.mul_apply,
      Finset.sum_eq_single (Fin.revPerm.symm r) (fun m _ hm => by
        rw [show d (Fin.revPerm.symm r) m = 0 from diagonal_apply_ne _ (Ne.symm hm),
          Matrix.zero_mul]) (by simp)]
    rw [hτid _ _ (by simpa using hrc), Matrix.mul_zero]
  have z2 : btr (Λ * (P * (d * τi) * P)) = 0 := by
    rw [btr_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik; rw [hΛ i i le_rfl, Matrix.zero_mul, Matrix.trace_zero]
    · rw [hdiag k i (Ne.symm hik), Matrix.mul_zero, Matrix.trace_zero]
  have z3 : btr (Λ * (P * (p.τ * (δV * Vi) * τi) * P)) = 0 :=
    btr_mul_of_strictLower hΛ (IsStrictUpperTri.rev_conj
      ((hτu.mul_strict (hV.mul_upper hVi)).mul_upper (isUpper_of_diag hτid)))
  have hN : IsUpper (δU * Ui) := hU.isUpper.mul hUi
  have hNU : δU * Ui * p.U = δU := by rw [Matrix.mul_assoc, hUiU, Matrix.mul_one]
  have hz := (hlin.xz_parts hupper hN (by rw [hNU]; exact hU) (d := d)
    (fun r c hrc => diagonal_apply_ne _ hrc) hV (by rw [hNU]; exact eF)).2
  rw [e1, z2, z3, add_zero, add_zero, btr_projLt_mul (hUi.mul_strict hU), ← Matrix.mul_assoc,
    Matrix.mul_assoc μ, hUUi, Matrix.mul_one, ← hNU, hμ _ hN, lpair_zPos hψ,
    zPull_eq hupper ψ hN (upperSol_spec hupper hN).choose_spec.1
      (upperSol_spec hupper hN).choose_spec.2, hz]
  simp [extendZero]

/-- **The chart pullback on `F`**: `dΦ_F*(gA⁻¹ U μ) = 0` (a chart variation of `F` is an upper
orbit tangent with no `ζ`-part). -/
theorem chartPull_third_F (hupper : UpperTangentIso p)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    {μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hμ : ∀ N, IsUpper N → btr (μ * (N * p.U)) = zPull p hupper ψ N)
    {gAi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hgAi : p.gA * gAi = 1)
    (hs : IsStrictUpperTri (gAi * p.U * μ * p.gA)) :
    ∀ k < paramCount a z,
      chartPull (insertionWord a) (scanChoices a z) p.x (gAi * p.U * μ) k = 0 := by
  have hgAi' : ∀ X, p.gA * (gAi * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hgAi, Matrix.one_mul]
  have key : ∀ ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R,
      ∑ k : Fin (paramCount a z),
        (chartPull (insertionWord a) (scanChoices a z) p.x (gAi * p.U * μ) k * ξx k).trace =
        0 := by
    intro ξx
    rw [← btr_mul_chartDiff_fin]
    obtain ⟨N, β, hN, hβ, e⟩ := chartDiff_upper a z p.unit_x (extendZero ξx)
    change _ = N * p.gA + p.gA * β at e
    have e' : UpperRel p (ξx, 0) N β := by
      unfold UpperRel
      simp only [extendZero_zero, chartDiff_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      exact e
    have tN : btr (gAi * p.U * μ * (N * p.gA)) = btr (μ * (N * p.U)) := by
      calc _ = btr ((gAi * p.U) * (μ * N * p.gA)) := by simp only [Matrix.mul_assoc]
        _ = btr ((μ * N * p.gA) * (gAi * p.U)) := btr_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc, hgAi']
    rw [e, Matrix.mul_add, btr_add, tN, hμ N hN, zPull_eq_zero hupper ψ hN hβ e',
      show gAi * p.U * μ * (p.gA * β) = gAi * p.U * μ * p.gA * β by
        simp only [Matrix.mul_assoc], btr_mul_eq_zero_of_strictUpper hs hβ, add_zero]
  intro k hk
  refine eq_zero_of_trace_mul fun M => ?_
  have e := key (Pi.single ⟨k, hk⟩ M)
  rwa [sum_trace_mul_single] at e

/-- **The chart pullback on `H`**: `dΦ_H*(gC⁻¹ μ U) = -ψ_ζ`, where `gC⁻¹ = c gA⁻¹ U`. -/
theorem chartPull_third_H (hupper : UpperTangentIso p)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    {μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hμ : ∀ N, IsUpper N → btr (μ * (N * p.U)) = zPull p hupper ψ N)
    {gAi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hgAi : p.gA * gAi = 1)
    (hs : IsStrictUpperTri (gAi * p.U * μ * p.gA))
    {Ui ci : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hUi : IsUpper Ui)
    (hUiU : Ui * p.U = 1) (hci : IsUpper ci) (hcci : p.c * ci = 1) :
    ∀ k < paramCount a (Fin.revPerm * a'),
      chartPull (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ
        (p.c * gAi * p.U * μ * p.U) k = -outZ ψ k := by
  have hgA : p.gA = p.U * p.gC * p.c := p.third
  have hUgC : ∀ X, p.U * (p.gC * X) = p.gA * (ci * X) := fun X => by
    rw [hgA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc p.c, hcci, Matrix.one_mul]
  have hgCc : p.gC * p.c = Ui * p.gA := by
    rw [hgA]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ui, hUiU, Matrix.one_mul]
  have key : ∀ ξζ : Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) R,
      ∑ k : Fin (paramCount a (Fin.revPerm * a')),
        (chartPull (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ
          (p.c * gAi * p.U * μ * p.U) k * ξζ k).trace =
        ∑ k : Fin (paramCount a (Fin.revPerm * a')), (-outZ ψ k * ξζ k).trace := by
    intro ξζ
    rw [← btr_mul_chartDiff_fin]
    obtain ⟨NC, βC, hNC, hβC, e⟩ := chartDiff_upper a (Fin.revPerm * a') p.unit_ζ (extendZero ξζ)
    change _ = NC * p.gC + p.gC * βC at e
    set N := -(p.U * NC * Ui) with hNdef
    have hN : IsUpper N := fun r c hcr => by
      rw [hNdef, Matrix.neg_apply, ((p.upper_U.1.mul hNC).mul hUi) r c hcr, neg_zero]
    have hβ : IsUpper (-(ci * βC * p.c)) := fun r c hcr => by
      rw [Matrix.neg_apply, ((hci.mul hβC).mul p.borel_c.1) r c hcr, neg_zero]
    have e' : UpperRel p (0, ξζ) N (-(ci * βC * p.c)) := by
      unfold UpperRel
      simp only [extendZero_zero, chartDiff_zero, zero_sub]
      rw [e, hNdef]
      conv_rhs => rw [hgA]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
        neg_add]
      rw [← Matrix.mul_assoc Ui p.U, hUiU, Matrix.one_mul, ← Matrix.mul_assoc p.c ci, hcci,
        Matrix.one_mul]
    have tN : btr (p.c * gAi * p.U * μ * p.U * (NC * p.gC)) = -btr (μ * (N * p.U)) := by
      have e1 : btr (p.c * gAi * p.U * μ * p.U * (NC * p.gC)) = btr (μ * (p.U * NC)) := by
        calc _ = btr (p.c * (gAi * p.U * μ * p.U * NC * p.gC)) := by simp only [Matrix.mul_assoc]
          _ = btr ((gAi * p.U * μ * p.U * NC * p.gC) * p.c) := btr_mul_comm _ _
          _ = btr (gAi * (p.U * μ * p.U * NC * Ui * p.gA)) := by
            simp only [Matrix.mul_assoc, hgCc]
          _ = btr ((p.U * μ * p.U * NC * Ui * p.gA) * gAi) := btr_mul_comm _ _
          _ = btr (p.U * (μ * p.U * NC * Ui)) := by
            simp only [Matrix.mul_assoc, hgAi, Matrix.mul_one]
          _ = btr ((μ * p.U * NC * Ui) * p.U) := btr_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc, hUiU, Matrix.mul_one]
      rw [e1, hNdef, Matrix.neg_mul, Matrix.mul_neg, btr_neg, neg_neg]
      simp only [Matrix.mul_assoc, hUiU, Matrix.mul_one]
    rw [e, Matrix.mul_add, btr_add, tN, hμ N hN, zPull_eq hupper ψ hN hβ e',
      show p.c * gAi * p.U * μ * p.U * (p.gC * βC) = (p.c * (gAi * p.U * μ * p.gA) * ci) * βC by
        simp only [Matrix.mul_assoc, hUgC],
      btr_mul_eq_zero_of_strictUpper ((p.borel_c.1.mul_strict hs).mul_upper hci) hβC, add_zero,
      ← Finset.sum_neg_distrib]
    simp only [Matrix.neg_mul, Matrix.trace_neg]
  intro k hk
  refine eq_of_trace_mul fun M => ?_
  have e := key (Pi.single ⟨k, hk⟩ M)
  rwa [sum_trace_mul_single, sum_trace_mul_single] at e

end IsDiff

end Counting
