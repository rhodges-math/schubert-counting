module

public import SchubertCounting.Paper.CountingLocalCover

/-!
# The kernel of the upper tangent map is zero

For `F = U' H'` the remaining condition on `F` is membership in
`U' B⁻ P_v E• = g B⁺ P_{w₀v} E•` by (4.3), so the kernel is again the tangent space to the same
intersection. In chart coordinates (`upperKernel_eq_zero`): if
`δgA(ξ_x) - U δgC(ξ_ζ) c ∈ gA 𝔟⁺`, then `δF = δgA(ξ_x)` is tangent to `U 𝔟⁻ U⁻¹ F = g 𝔟⁺ g⁻¹ F`
(since `U P_{w₀} = g (τ V)⁻¹`), so `δG = g⁻¹ δF` is tangent to both orbits through `G`. Since the
chart covers the tangent space (`chartTangentCover_chart`) it is a chart variation of `G`, and the
pair `(ξ_x, ξ_y)` lies in the kernel of the tangent map of the pair; hence `ξ_x = 0`
(`PairTangentIso`), and then `ξ_ζ = 0` by injectivity of the chart differential of `H`
(`chartDiff_eq_zero_of_upper`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- A lower triangular matrix with invertible diagonal blocks has a lower triangular two-sided
inverse. -/
theorem exists_lowerTri_inv {Q : Type*} [Ring Q] {M : Matrix (Fin n) (Fin n) Q}
    (hM : IsLowerTri M) (hd : ∀ k, IsUnit (M k k)) :
    ∃ Mi : Matrix (Fin n) (Fin n) Q, IsLowerTri Mi ∧ Mi * M = 1 ∧ M * Mi = 1 := by
  set P : Matrix (Fin n) (Fin n) Q := permBlock Fin.revPerm
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hB : InUpperBorel (P * M * P) := by
    refine ⟨fun r c hcr => ?_, fun k => ?_⟩
    · rw [permBlock_mul_mul_permBlock_apply]
      exact hM _ _ (by simpa [Fin.rev_lt_rev] using hcr)
    · rw [permBlock_mul_mul_permBlock_apply]
      simpa using hd (Fin.rev k)
  obtain ⟨Y, hY, hl, hr⟩ := hB.exists_inv
  refine ⟨P * Y * P, fun r c hrc => ?_, ?_, ?_⟩
  · rw [permBlock_mul_mul_permBlock_apply]
    exact hY.1 _ _ (by simpa [Fin.rev_lt_rev] using hrc)
  · calc P * Y * P * M = P * (Y * (P * M * P)) * P := by
          simp only [Matrix.mul_assoc]; rw [hPP, Matrix.mul_one]
      _ = 1 := by rw [hl, Matrix.mul_one, hPP]
  · calc M * (P * Y * P) = P * ((P * M * P) * Y) * P := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P, hPP, Matrix.one_mul]
      _ = 1 := by rw [hr, Matrix.mul_one, hPP]

/-- `P_{w₀} L P_{w₀}` is upper triangular for `L` lower triangular. -/
theorem isUpper_rev_conj_ring {Q : Type*} [Ring Q] {L : Matrix (Fin n) (Fin n) Q}
    (hL : IsLowerTri L) : IsUpper (permBlock Fin.revPerm * L * permBlock Fin.revPerm) :=
  fun r c hcr => by
    rw [permBlock_mul_mul_permBlock_apply]
    exact hL _ _ (by simpa [Fin.rev_lt_rev] using hcr)

variable {K : Type*} [Field K] {h : ℕ}

/-- **The kernel of the upper tangent map is zero**: if
`δgA(ξ_x) - U δgC(ξ_ζ) c = gA β` with `β` upper, then `ξ_x = 0` and `ξ_ζ = 0`. -/
theorem upperKernel_eq_zero {a a' z : Equiv.Perm (Fin n)} (p : ChartPoint K n h a a' z)
    (hpair : PairTangentIso p) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hv : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a)
    {ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K}
    {ξζ : Fin (paramCount a (Fin.revPerm * a')) → Matrix (Fin h) (Fin h) K}
    {β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hβ : IsUpper β)
    (e : chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) -
      p.U * chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ (extendZero ξζ) *
        p.c = p.gA * β) : ξx = 0 ∧ ξζ = 0 := by
  set P : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) := permBlock Fin.revPerm with hPdef
  have hPP : P * P = 1 := permBlock_rev_mul_self
  set X := shearX a z p.x
  set Xi := shearXInv a z p.x
  set Y := shearX a' z p.y
  set Yi := shearXInv a' z p.y
  set Z := shearX a (Fin.revPerm * a') p.ζ
  set Zi := shearXInv a (Fin.revPerm * a') p.ζ
  have hgA : p.gA = X * permBlock z := chartMatrix_eq hz p.x
  have hgB : p.gB = Y * permBlock z := chartMatrix_eq hz' p.y
  have hgC : p.gC = Z * permBlock (Fin.revPerm * a') := chartMatrix_eq hv p.ζ
  have hXl : Xi * X = 1 := shearXInv_mul_shearX a z p.x
  have hYr : Y * Yi = 1 := shearX_mul_shearXInv a' z p.y
  have hZl : Zi * Z = 1 := shearXInv_mul_shearX a _ p.ζ
  have hXi := isLowerUni_shearXInv (Q := Matrix (Fin h) (Fin h) K) hz p.x
  have hY := isLowerUni_shearX (Q := Matrix (Fin h) (Fin h) K) hz' p.y
  have hZi := isLowerUni_shearXInv (Q := Matrix (Fin h) (Fin h) K) hv p.ζ
  obtain ⟨δX, hδX, eX⟩ := chartDiff_lower hz p.x (extendZero ξx)
  obtain ⟨δZ, hδZ, eZ⟩ := chartDiff_lower hv p.ζ (extendZero ξζ)
  obtain ⟨Ui, -, hUl, hUr⟩ := p.upper_U.inUpperBorel.exists_inv
  obtain ⟨ci, hci, hcl, hcr⟩ := p.borel_c.exists_inv
  obtain ⟨bi, hbi, hbl, hbr⟩ := p.borel_b.exists_inv
  have hWB := p.diag_τ.inUpperBorel.mul p.upper_V.inUpperBorel
  obtain ⟨Wi, hWi, hWl, hWr⟩ := hWB.exists_inv
  set W := p.τ * p.V
  have hT : p.T = p.U * P * W := by rw [p.factor]; simp only [W, Matrix.mul_assoc]; rfl
  have hpr : p.T * p.gB = p.gA * p.b := p.pair
  -- a lower inverse of `g`
  set Mid := Xi * p.T * Y
  have hMid : Mid = permBlock z * p.b * permBlock z⁻¹ := by
    have h1 : p.T * Y * permBlock z = X * permBlock z * p.b := by
      rw [Matrix.mul_assoc, ← hgB, hpr, hgA]
    calc Mid = Xi * (p.T * Y * permBlock z) * permBlock z⁻¹ := by
          simp only [Mid, Matrix.mul_assoc]
          rw [permBlock_mul, mul_inv_cancel, permBlock_one, Matrix.mul_one]
      _ = permBlock z * p.b * permBlock z⁻¹ := by
          rw [h1]; simp only [← Matrix.mul_assoc]; rw [hXl, Matrix.one_mul]
  have hMidl : IsLowerTri Mid := IsLowerTri.mul (IsLowerTri.mul hXi.1 p.lower) hY.1
  have hMidd : ∀ k, IsUnit (Mid k k) := fun k => by
    rw [hMid, permBlock_mul_mul_permBlock_apply]
    simpa [Equiv.Perm.inv_def] using p.borel_b.2 (z.symm k)
  obtain ⟨Midi, hMidi, hMl, hMr⟩ := exists_lowerTri_inv hMidl hMidd
  set Ti := Y * Midi * Xi
  have hTX : p.T = X * Mid * Yi := by
    simp only [Mid, Matrix.mul_assoc]
    rw [hYr, Matrix.mul_one, ← Matrix.mul_assoc X Xi, shearX_mul_shearXInv, Matrix.one_mul]
  have hTl : Ti * p.T = 1 := by
    rw [hTX]; simp only [Ti, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xi X, hXl, Matrix.one_mul, ← Matrix.mul_assoc Midi Mid, hMl,
      Matrix.one_mul, hYr]
  have hTr : p.T * Ti = 1 := by
    rw [hTX]; simp only [Ti, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yi Y, shearXInv_mul_shearX, Matrix.one_mul,
      ← Matrix.mul_assoc Mid Midi, hMr, Matrix.one_mul, shearX_mul_shearXInv]
  have hTi : IsLowerTri Ti := IsLowerTri.mul (IsLowerTri.mul hY.1 hMidi) hXi.1
  have hTiU : Ti = Wi * P * Ui := by
    have h1 : p.T * (Wi * P * Ui) = 1 := by
      rw [hT]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wi, hWr, Matrix.one_mul, ← Matrix.mul_assoc P P, hPP,
        Matrix.one_mul, hUr]
    calc Ti = Ti * (p.T * (Wi * P * Ui)) := by rw [h1, Matrix.mul_one]
      _ = Wi * P * Ui := by rw [← Matrix.mul_assoc, hTl, Matrix.one_mul]
  -- the variation of `H` conjugated by `U` is a conjugate of an upper variation by `g`
  set L := δZ * Zi
  set L' := Wi * (P * L * P) * W
  have hL' : IsUpper L' :=
    (hWi.1.mul (isUpper_rev_conj_ring ((hδZ.isLowerTri').mul hZi.1))).mul hWB.1
  have hUL : p.U * L * Ui = p.T * L' * Ti := by
    rw [hTiU, hT]
    simp only [L', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wi, hWr, Matrix.one_mul, ← Matrix.mul_assoc P P, hPP,
      Matrix.one_mul, ← Matrix.mul_assoc W Wi, hWr, Matrix.one_mul, ← Matrix.mul_assoc P P, hPP,
      Matrix.one_mul]
  have hdA : chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) =
      δX * Xi * p.gA := by
    rw [eX, hgA, Matrix.mul_assoc δX Xi, ← Matrix.mul_assoc Xi, hXl, Matrix.one_mul]
  have hdC : p.U * chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ
      (extendZero ξζ) * p.c = p.T * L' * Ti * p.gA := by
    rw [eZ, ← hUL]
    have h3 : p.gA = p.U * p.gC * p.c := p.third
    rw [h3, hgC]
    simp only [L, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ui p.U, hUl, Matrix.one_mul, ← Matrix.mul_assoc Zi Z, hZl,
      Matrix.one_mul]
  have E1 : δX * Xi * p.gA = p.T * L' * Ti * p.gA + p.gA * β := by
    rw [← hdA, ← hdC, ← e]; abel
  -- `δG = g⁻¹ δF b` lies in both orbit tangents through `G`
  have hTigA : Ti * p.gA = p.gB * bi := by
    rw [← Matrix.mul_one (Ti * p.gA), ← hbr, ← Matrix.mul_assoc, Matrix.mul_assoc Ti, ← hpr,
      ← Matrix.mul_assoc, hTl, Matrix.one_mul]
  have hgB' : p.gB = Ti * p.gA * p.b := by
    rw [hTigA, Matrix.mul_assoc, hbl, Matrix.mul_one]
  have hcov : L' * p.gB = Ti * (δX * Xi) * p.T * p.gB + p.gB * -(bi * β * p.b) := by
    have h1 : Ti * (δX * Xi) * p.T * p.gB =
        Ti * (p.T * L' * Ti * p.gA + p.gA * β) * p.b := by
      rw [Matrix.mul_assoc _ p.T, hpr, ← E1]; simp only [Matrix.mul_assoc]
    rw [h1, hgB']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_neg]
    rw [← Matrix.mul_assoc Ti p.T, hTl, Matrix.one_mul, ← Matrix.mul_assoc p.b bi, hbr,
      Matrix.one_mul]
    abel
  obtain ⟨ξy, β', hβ', eY⟩ := chartTangentCover_chart hz' p.unit_y hL'
    (IsLowerTri.mul (IsLowerTri.mul hTi ((hδX.isLowerTri').mul hXi.1)) p.lower)
    (fun r c hrc => by rw [Matrix.neg_apply, ((hbi.1.mul hβ).mul p.borel_b.1) r c hrc, neg_zero])
    hcov
  -- the pair `(ξ_x, ξ_y)` is in the kernel of the tangent map of the pair
  obtain ⟨ξ₀, -, huniq⟩ := hpair 0 (fun i j _ => rfl)
  have k1 := huniq (ξx, ξy) ⟨bi * β * p.b - β', fun r c hrc => by
    rw [Matrix.sub_apply, ((hbi.1.mul hβ).mul p.borel_b.1) r c hrc, hβ' r c hrc, sub_zero], by
    change chartDiff _ _ p.x (extendZero ξx) * p.b - p.T * chartDiff _ _ p.y (extendZero ξy) = _
    rw [hdA, eY, E1, Matrix.zero_mul, zero_add]
    change (p.T * L' * Ti * p.gA + p.gA * β) * p.b - p.T * (L' * p.gB + p.gB * β') = _
    rw [hgB']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc p.T Ti, hTr, Matrix.one_mul, ← Matrix.mul_assoc p.b bi, hbr,
      Matrix.one_mul]
    abel⟩
  have k2 := huniq (0, 0) ⟨0, fun r c _ => rfl, by
    simp only [extendZero_zero, chartDiff_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      add_zero]⟩
  have hx : ξx = 0 := congrArg Prod.fst (k1.trans k2.symm)
  refine ⟨hx, ?_⟩
  -- then `δgC(ξ_ζ) ∈ gC 𝔟⁺`, so `ξ_ζ = 0`
  rw [hx, extendZero_zero, chartDiff_zero, zero_sub] at e
  set dC := chartDiff (insertionWord a) (scanChoices a (Fin.revPerm * a')) p.ζ (extendZero ξζ)
  have e3 : p.U * dC * p.c = -(p.gA * β) := by rw [← e, neg_neg]
  have h3 : p.gA = p.U * p.gC * p.c := p.third
  have eC : dC = p.gC * -(p.c * β * ci) := by
    calc dC = Ui * (p.U * dC * p.c) * ci := by
          simp only [Matrix.mul_assoc]
          rw [hcr, Matrix.mul_one, ← Matrix.mul_assoc Ui, hUl, Matrix.one_mul]
      _ = p.gC * -(p.c * β * ci) := by
          rw [e3, h3]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Ui p.U, hUl, Matrix.one_mul]
  funext j
  have := chartDiff_eq_zero_of_upper hv p.unit_ζ (fun r c hrc => by
    rw [Matrix.neg_apply, ((p.borel_c.1.mul hβ).mul hci.1) r c hrc, neg_zero]) eC j.1 j.2
  simpa [extendZero, j.2] using this

end Counting
