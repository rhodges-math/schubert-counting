module

public import SchubertCounting.Paper.CountingDifferentialPairRep
public import SchubertCounting.Paper.CountingTangentOneChartWord

/-!
# The alternating part on the pair (the differential identity)

For covectors `φ, ψ` supported on `x, y`, the alternating part of `D R_g D*` is `tr(η_φ π_g η_ψ)`
(`targetForm_sub_targetAdj`). With the special representatives (`IsDiff.exists_rep_pair`) and
`κ = gB⁻¹ η`, the translation formula `θ π_g θ* = π_{gF} - g_* π_F (g_*)*` splits it as
`π_F(bκ_φ, bκ_ψ)` minus `π_G(κ_φ g, κ_ψ g)` (`altForm_mul_flag`, `g gB = gA b`). The one-chart
formula (`oneChart`) evaluates both in the charts, the chart pullbacks are `ψ_x` and `-ψ_y`
(`IsDiff.chartPull_pair`), and the result is the alternating part of `𝒦` on `x, y`
(`kForm_alt_pair`): `IsDiff.form_alt_pair`.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {K : Type*} [Field K] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

namespace IsDiff

variable {p : ChartPoint K n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}

/-- The splitting by the translation formula of `tr(η_φ π_g η_ψ)` along `g gB = gA b`. -/
theorem btr_altForm_pair (p : ChartPoint K n h a a' z)
    {gBi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (h2 : p.gB * gBi = 1)
    (ηφ ηψ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    btr (ηφ * altForm p.T ηψ) =
      btr ((p.b * gBi * ηφ) * (rzero (p.gA * (p.b * gBi * ηψ)) * p.gA)) -
        btr ((gBi * ηφ * p.T) * (rzero (p.gB * (gBi * ηψ * p.T)) * p.gB)) := by
  have hf := altForm_mul_flag p.T p.gB (gBi * ηψ)
  rw [← Matrix.mul_assoc p.gB gBi ηψ, h2, Matrix.one_mul, p.pair] at hf
  have e1 : btr (ηφ * altForm p.T ηψ) = btr ((gBi * ηφ) * (altForm p.T ηψ * p.gB)) := by
    conv_lhs => rw [← Matrix.one_mul ηφ, ← h2]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, btr_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : btr (gBi * ηφ * (rzero (p.gA * p.b * (gBi * ηψ)) * (p.gA * p.b))) =
      btr ((p.b * gBi * ηφ) * (rzero (p.gA * (p.b * gBi * ηψ)) * p.gA)) := by
    rw [show gBi * ηφ * (rzero (p.gA * p.b * (gBi * ηψ)) * (p.gA * p.b)) =
      (gBi * ηφ * rzero (p.gA * (p.b * gBi * ηψ)) * p.gA) * p.b by
        simp only [Matrix.mul_assoc], btr_mul_comm]
    simp only [Matrix.mul_assoc]
  have e3 : btr (gBi * ηφ * (p.T * (rzero (p.gB * (gBi * ηψ * p.T)) * p.gB))) =
      btr ((gBi * ηφ * p.T) * (rzero (p.gB * (gBi * ηψ * p.T)) * p.gB)) := by
    simp only [Matrix.mul_assoc]
  rw [e1, hf, Matrix.mul_sub, btr_sub, e2, e3]

/-- **The alternating part on the pair** (the differential identity, `z ≤ a`, `z ≤ a'`): for
`φ, ψ` supported on `x, y`, the alternating parts of `D R_g D*` and `𝒦` agree. -/
theorem form_alt_pair (hD : IsDiff p D) (hpair : PairTangentIso p)
    (hzA : (permutationCoxeterSystem n).BruhatLE z a)
    (hzB : (permutationCoxeterSystem n).BruhatLE z a')
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}
    (hφ : SupportedOn IsXPos φ) (hψ : SupportedOn IsXPos ψ) :
    hD.form φ ψ - hD.form ψ φ = lpair φ (kForm p.rows ψ) - lpair ψ (kForm p.rows φ) := by
  obtain ⟨gBi, h1, h2⟩ := factorProd_exists_inv (insertionWord a') (scanChoices a' z) p.y
  have h1' : gBi * p.gB = 1 := h1
  have h2' : p.gB * gBi = 1 := h2
  obtain ⟨ηφ, rφ, sφ⟩ := hD.exists_rep_pair hpair hφ h1'
  obtain ⟨ηψ, rψ, sψ⟩ := hD.exists_rep_pair hpair hψ h1'
  rw [← hD.form_eq rφ rψ, ← hD.form_eq rψ rφ, kForm_alt_pair p hφ hψ, btr_mul_comm ηψ,
    btr_targetForm_mul, ← btr_sub, ← Matrix.mul_sub, targetForm_sub_targetAdj,
    btr_altForm_pair p h2']
  set uA : ℕ → (Matrix (Fin h) (Fin h) K)ˣ := fun k => (p.unit_x k).unit
  set uB : ℕ → (Matrix (Fin h) (Fin h) K)ˣ := fun k => (p.unit_y k).unit
  have huA : unitVals uA = p.x := funext fun k => (p.unit_x k).unit_spec
  have huB : unitVals uB = p.y := funext fun k => (p.unit_y k).unit_spec
  have hgA : shearX a z (unitVals uA) * permBlock z = p.gA := by
    rw [← chartMatrix_eq hzA, huA]
  have hgB : shearX a' z (unitVals uB) * permBlock z = p.gB := by
    rw [← chartMatrix_eq hzB, huB]
  have kA : ∀ η, IsStrictUpperTri (gBi * η * p.gA) →
      IsStrictUpperTri (p.b * gBi * η * (shearX a z (unitVals uA) * permBlock z)) := by
    intro η hs
    rw [hgA]
    have := p.borel_b.1.mul_strict hs
    simpa only [Matrix.mul_assoc] using this
  have kB : ∀ η, IsStrictUpperTri (gBi * η * p.gA) →
      IsStrictUpperTri (gBi * η * p.T * (shearX a' z (unitVals uB) * permBlock z)) := by
    intro η hs
    rw [hgB, Matrix.mul_assoc _ p.T, p.pair, ← Matrix.mul_assoc]
    exact hs.mul_upper p.borel_b.1
  have hA := oneChart hzA uA _ _ (kA ηψ sψ) (kA ηφ sφ)
  have hB := oneChart hzB uB _ _ (kB ηψ sψ) (kB ηφ sφ)
  rw [hgA, huA] at hA
  rw [hgB, huB] at hB
  rw [hA, hB]
  obtain ⟨cφA, cφB⟩ := hD.chartPull_pair hpair hzA hzB hφ rφ h2'
  obtain ⟨cψA, cψB⟩ := hD.chartPull_pair hpair hzA hzB hψ rψ h2'
  have lA : ∀ k, k < p.rowsX.length → k < paramCount a z := fun k hk => by
    rwa [p.rowsX_length] at hk
  have lB : ∀ k, k < p.rowsY.length → k < paramCount a' z := fun k hk => by
    rwa [p.rowsY_length] at hk
  change piForm p.rowsX _ _ - piForm p.rowsY _ _ = _
  rw [piForm_congr p.rowsX (ψ' := outX φ) (ψ := outX ψ) (fun k hk => cφA k (lA k hk))
      (fun k hk => cψA k (lA k hk)),
    piForm_congr p.rowsY (ψ' := fun k => -outY φ k) (ψ := fun k => -outY ψ k)
      (fun k hk => cφB k (lB k hk)) (fun k hk => cψB k (lB k hk)), piForm_neg_neg]

end IsDiff

end Counting
