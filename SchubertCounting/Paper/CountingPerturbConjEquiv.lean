module

public import SchubertCounting.Paper.CountingPerturbConjMap

/-! # The change of chart commutes with the diagonal action

Finally reversal conjugates the diagonal group by `P_{w₀}`. A block diagonal with entries `L_i`
sends a chart parameter `q` at `(p, c)` to `L_c q L_p⁻¹`. For a common
flag `D P_π X(q B) P_{z₁}` the relative multipliers `Λ` on the old chart become `Λ ∘ π⁻¹` on the
new chart: **`flagChange_diag`** states
`S ∘ (relative diagonal action on the old chart) = (relative diagonal action on the new chart) ∘
(S, λ ∘ π⁻¹)` as formal maps (`diagChange`).
-/

@[expose] public section

universe u

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n h : ℕ}

local notation "Ser" p:max => MvPowerSeries (Fin p × Fin h × Fin h) K

/-- **The change of chart with the multipliers**: the chart variables of the new chart go to the
change of chart `S`, the multiplier variables at `r` to those at `π⁻¹ r`. -/
noncomputable def diagChange {a₂ z₂ : Equiv.Perm (Fin n)}
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) (d : Fin n → K)
    (π a₁ z₁ : Equiv.Perm (Fin n)) (q q' : ℕ → K) (h : ℕ) :
    diagVars a₂ z₂ h → MvPowerSeries (diagVars a₁ z₁ h) K :=
  Sum.elim (fun p => MvPowerSeries.subst (chartIncl a₁ z₁ h) (flagChange hz₂ d π a₁ z₁ q q' h p))
    fun t => X (Sum.inr (π.symm t.1, t.2))

/-- The change of chart with the multipliers is a substitution. -/
theorem hasSubst_diagChange [NeZero h] {a₁ z₁ a₂ z₂ π : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q q' : ℕ → K} (hw : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j))
    (hq' : ∀ i, q' i ≠ 0) {b₀ : Matrix (Fin n) (Fin n) K} (hb₀ : InUpperBorel b₀)
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀) :
    HasSubst (diagChange hz₂ d π a₁ z₁ q q' h) := by
  refine hasSubst_of_constantCoeff_zero fun s => ?_
  rcases s with p | t
  · exact constantCoeff_subst_eq_zero hasSubst_chartIncl (fun _ => constantCoeff_X _)
      (flagChange_mem (v := v) (h := h) hz₁ hz₂ hd hw hq' hb₀ hc p).2
  · exact constantCoeff_X _

/-- **The change of chart commutes with the diagonal action.** Substituting the relative diagonal
action of the old chart into the change of chart `S` equals substituting `(S, λ ∘ π⁻¹)` into the
relative diagonal action of the new chart. -/
theorem flagChange_diag [NeZero h] {a₁ z₁ a₂ z₂ π : Equiv.Perm (Fin n)}
    (hz₁ : (permutationCoxeterSystem n).BruhatLE z₁ a₁)
    (hz₂ : (permutationCoxeterSystem n).BruhatLE z₂ a₂) {d : Fin n → K} (hd : ∀ r, d r ≠ 0)
    {q q' : ℕ → K} (hw : IndepVals fun j : Fin (paramCount a₁ z₁) => v (q j))
    (hq' : ∀ i, q' i ≠ 0) {b₀ : Matrix (Fin n) (Fin n) K} (hb₀ : InUpperBorel b₀)
    (hc : diagonal d * permBlock π * chartMatrix a₁ z₁ q = chartMatrix a₂ z₂ q' * b₀)
    (hR : InRichardson a₂ z₂ (rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)))
    (p : Fin (paramCount a₂ z₂) × Fin h × Fin h) :
    MvPowerSeries.subst (diagRel a₁ z₁ h) (flagChange hz₂ d π a₁ z₁ q q' h p) =
      MvPowerSeries.subst (diagChange hz₂ d π a₁ z₁ q q' h) (diagRel (K := K) a₂ z₂ h p) := by
  have hT := hasSubst_diagChange (v := v) (h := h) hz₁ hz₂ hd hw hq' hb₀ hc
  set ψ := substAlgHom (R := K) (hasSubst_diagRel (K := K) (a := a₁) (z := z₁) (h := h))
  set ι := substAlgHom (R := K) (hasSubst_chartIncl (K := K) (a := a₁) (z := z₁) (h := h))
  set χ := substAlgHom (R := K) hT
  set G := rotRep d π a₁ z₁ q (relVar (K := K) (paramCount a₁ z₁) h)
  obtain ⟨Oc, hOi, hOii⟩ :=
    chartMatrix_coords_blocks (R := MvPowerSeries (Fin (paramCount a₁ z₁) × Fin h × Fin h) K)
      h hz₂
  have hG₁ : G.map (ccMat K h _) = (chartMatrix a₂ z₂ (fun j => algebraMap K
      (Matrix (Fin h) (Fin h) (MvPowerSeries (Fin (paramCount a₁ z₁) × Fin h × Fin h) K))
        (q' j)) * b₀.map (algebraMap K _)).map (ccMat K h _) := by
    rw [rotRep_map_const (relVar_const _ h), hc, Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
      chartMatrix_map_hom, chartMatrix_map_hom]
    simp only [Function.comp_def, ccMat_algebraMap]
  have hread : ∀ j, IsReadable (Oc j) G := fun j =>
    isReadable_of_map_eq hG₁ (hOi _ (fun i => (isUnit_iff_ne_zero.2 (hq' i)).map _) _
      (inUpperBorel_map_hom _ hb₀) j).1
  obtain ⟨qh, bh, hqh, hbh, hGe, -⟩ := hOii G hR hread
  -- the multipliers on the old chart and on the new chart
  set Λ : Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries (diagVars a₁ z₁ h) K) :=
    fun r => multBlk (σ := Fin (paramCount a₁ z₁) × Fin h × Fin h) n h r
  set M : Fin n → Matrix (Fin h) (Fin h) (MvPowerSeries (diagVars a₁ z₁ h) K) :=
    fun r => Λ (π.symm r)
  have hΛ : ∀ r, IsUnit (Λ r) := fun r => isUnit_multBlk r
  -- the varied flag after the substitutions
  have hGψ : G.map (ψ : Ser (paramCount a₁ z₁) →+* MvPowerSeries (diagVars a₁ z₁ h) K).mapMatrix =
      rotRep d π a₁ z₁ q (diagRelBlk (K := K) a₁ z₁ h) := by
    rw [rotRep_map]
    congr 1
    funext j
    exact relVar_map_diagRel j
  have hGι : G.map (ι : Ser (paramCount a₁ z₁) →+* MvPowerSeries (diagVars a₁ z₁ h) K).mapMatrix =
      rotRep d π a₁ z₁ q (chartBlk (K := K) (τ := Fin n × Fin h × Fin h) _ h) := by
    rw [rotRep_map]
    congr 1
    funext j
    exact relVar_map_chartIncl j
  have hdiag : rotRep d π a₁ z₁ q (diagRelBlk (K := K) a₁ z₁ h) * diagonal (fun c => Λ (z₁ c)) =
      diagonal M * rotRep d π a₁ z₁ q (chartBlk (K := K) (τ := Fin n × Fin h × Fin h) _ h) := by
    rw [rotRep_eq_map, rotRep_eq_map, Matrix.mul_assoc]
    have e : chartMatrix a₁ z₁ (fun j => (C (q j) : MvPowerSeries (diagVars a₁ z₁ h) K) •
        diagRelBlk a₁ z₁ h j) = chartMatrix a₁ z₁ (conjChart a₁ z₁ Λ (fun r => Ring.inverse (Λ r))
          fun j => (C (q j) : MvPowerSeries (diagVars a₁ z₁ h) K) • chartBlk (K := K) _ h j) := by
      congr 1
      funext j
      exact (conjChart_chartBlk a₁ z₁ q j).symm
    rw [e, ← diagonal_mul_chartMatrix hz₁ Λ _ fun r => Ring.inverse_mul_cancel _ (hΛ r),
      ← Matrix.mul_assoc, dpMap_mul_diagonal, Matrix.mul_assoc]
  set ιm := (ι : Ser (paramCount a₁ z₁) →+* MvPowerSeries (diagVars a₁ z₁ h) K).mapMatrix
    (m := Fin h)
  have hM : ∀ r, Ring.inverse (M r) * M r = 1 := fun r => Ring.inverse_mul_cancel _ (hΛ _)
  have hunit : ∀ k, IsUnit (conjChart a₂ z₂ M (fun r => Ring.inverse (M r))
      (fun k => ιm (qh k)) k) := by
    intro k
    rw [conjChart]
    split_ifs
    · exact ((hΛ _).mul ((hqh k).map _)).mul (hΛ _).ringInverse
    · exact (hqh k).map _
  have hread' : ∀ j, readPar K hz₂ (G.map (ψ : Ser (paramCount a₁ z₁) →+*
      MvPowerSeries (diagVars a₁ z₁ h) K).mapMatrix) j =
        conjChart a₂ z₂ M (fun r => Ring.inverse (M r)) (fun k => ιm (qh k)) j := by
    intro j
    have e1 : rotRep d π a₁ z₁ q (diagRelBlk (K := K) a₁ z₁ h) = diagonal M *
        rotRep d π a₁ z₁ q (chartBlk (K := K) (τ := Fin n × Fin h × Fin h) _ h) *
          diagonal (fun c => Ring.inverse (Λ (z₁ c))) := by
      rw [← hdiag, Matrix.mul_assoc, diagonal_mul_diagonal]
      simp only [Ring.mul_inverse_cancel _ (hΛ _), diagonal_one, Matrix.mul_one]
    have e2 : rotRep d π a₁ z₁ q (chartBlk (K := K) (τ := Fin n × Fin h × Fin h) _ h) =
        chartMatrix a₂ z₂ (fun k => ιm (qh k)) * bh.map ιm := by
      rw [← hGι, hGe, Matrix.map_mul, chartMatrix_map_hom]
    rw [hGψ, e1, e2, ← Matrix.mul_assoc, diagonal_mul_chartMatrix hz₂ M _ hM, Matrix.mul_assoc,
      Matrix.mul_assoc]
    refine readPar_chart hz₂ hunit ?_ j
    exact (inUpperBorel_diagonal_units fun c => hΛ _).mul ((inUpperBorel_map_hom _ hbh).mul
      (inUpperBorel_diagonal_units fun c => (hΛ _).ringInverse))
  set χm := (χ : MvPowerSeries (diagVars a₂ z₂ h) K →+*
    MvPowerSeries (diagVars a₁ z₁ h) K).mapMatrix (m := Fin h)
  have hχM : ∀ r, χm (multBlk (σ := Fin (paramCount a₂ z₂) × Fin h × Fin h) n h r) = M r := by
    intro r
    refine Matrix.ext fun i l => ?_
    simp only [χm, M, Λ, RingHom.mapMatrix_apply, Matrix.map_apply, multBlk, Matrix.add_apply,
      Matrix.of_apply, RingHom.coe_coe, map_add, algHom_one_apply]
    rw [coe_substAlgHom, subst_X hT]
    rfl
  have hιq : ∀ j : Fin (paramCount a₂ z₂), ιm (qh j) =
      (C (q' j) : MvPowerSeries (diagVars a₁ z₁ h) K) •
      χm (chartBlk (K := K) (τ := Fin n × Fin h × Fin h) (paramCount a₂ z₂) h j) := by
    intro j
    have hpar : readPar K hz₂ G j = qh j := by rw [hGe]; exact readPar_chart hz₂ hqh hbh _
    refine Matrix.ext fun i l => ?_
    simp only [ιm, χm, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.coe_coe, chartBlk, Matrix.add_apply, Matrix.of_apply, dite_eq_left j.isLt, map_add,
      algHom_one_apply]
    rw [coe_substAlgHom hT, subst_X hT, ← hpar]
    simp only [diagChange, Sum.elim_inl, flagChange, Fin.eta]
    rw [← coe_substAlgHom hasSubst_chartIncl, map_sub, map_mul,
      show ι (C (q' j)⁻¹) = C (q' j)⁻¹ from ι.commutes _, algHom_one_apply, add_sub_cancel,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hq' j), map_one, one_mul]
  obtain ⟨j, i, l⟩ := p
  have hO := isReadable_rotRep hz₂ hq' hb₀ hc (relVar_const (K := K) (paramCount a₁ z₁) h) j
  rw [← coe_substAlgHom (hasSubst_diagRel (K := K) (a := a₁) (z := z₁) (h := h)),
    ← coe_substAlgHom hT]
  simp only [flagChange, diagRel]
  rw [map_sub, map_mul, show ψ (C (q' j)⁻¹) = C (q' j)⁻¹ from ψ.commutes _, algHom_one_apply]
  change C (q' j)⁻¹ * (ψ : Ser (paramCount a₁ z₁) →+* MvPowerSeries (diagVars a₁ z₁ h) K).mapMatrix
    (readPar K hz₂ G j) i l - _ = χm (diagRelBlk a₂ z₂ h j - 1) i l
  rw [readPar_map _ hz₂ hO, hread', map_sub, map_one, conjChart, dite_eq_left j.isLt, diagRelBlk,
    dite_eq_left j.isLt, map_mul, map_mul, map_ringInverse _ (isUnit_multBlk _), hχM, hχM, hιq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (hq' j), map_one, one_mul, Matrix.sub_apply]

end Counting
