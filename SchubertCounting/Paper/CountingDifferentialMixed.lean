module

public import SchubertCounting.Paper.CountingDifferentialThird

/-!
# The mixed blocks against `x, y` (the differential identity)

For a covector `ψ` supported on `x, y` with the representative `η` of `IsDiff.exists_rep_pair`, put
`P_L = g η`. Then `R_g η = diag(P_L) g + δg''` with `δg'' = (P_L)_> g - g (η g)_>`. The first term
is the diagonal action with list `Γ(diag P_L, 0)`; for `δg''` the `ζ`-part vanishes, because
`(P_L)_>` is an upper orbit tangent of `F` that is also a lower orbit tangent, hence a chart
variation of `F` (`ChartTangentCover`, the tangent form of the recovery of the chart parameters).
Hence the blocks of `D R_g D*` in rows `ζ` against `x, y` are those of `𝒦` (`IsDiff.form_mixed`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- **Recovery of the chart parameters in tangent form, for the chart of `F`**: every upper orbit
tangent `N gA` of `F` that is also a lower orbit tangent (modulo `gA 𝔟⁺`) is a chart variation of
`F`. -/
def ChartTangentCover (p : ChartPoint R n h a a' z) : Prop :=
  ∀ N N' β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsUpper N → IsLowerTri N' →
    IsUpper β → N * p.gA = N' * p.gA + p.gA * β →
    ∃ (ξ : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R) (β' : Matrix (Fin n) (Fin n)
      (Matrix (Fin h) (Fin h) R)), IsUpper β' ∧
      chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξ) = N * p.gA + p.gA * β'

/-- Rows of the chart of `F` against rows of the chart of `G` have zero blocks. -/
theorem diagBlock_inl_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → DiagRow (Fin n ⊕ Fin n) R h)
    {i j : ι} {r r' : DiagRow (Fin n) R h} (hi : rows i = r.inl) (hj : rows j = r'.inr)
    (m : Matrix (Fin h) (Fin h) R) : diagBlock rows i j m = 0 := by
  simp [diagBlock, diagAct, diagActAdj_single, hi, hj, DiagRow.inl, DiagRow.inr]

/-- **`Γ(l, 0)` against `ζ` is `𝒦 ψ`** for `ψ` supported on `x, y` and `l` the left part of
`Γ* ψ`: in rows `ζ` the blocks of `𝒦` against `x` are those of `Γ Γ*`, and against `y` they
vanish. -/
theorem lpair_gam_zeta (p : ChartPoint R n h a a' z)
    {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hφ : SupportedOn IsZPos φ)
    (hψ : SupportedOn IsXPos ψ) :
    lpair φ (p.gam (fun k => diagActAdj p.rows ψ (Sum.inl k)) fun _ => 0) =
      lpair φ (kForm p.rows ψ) := by
  rw [lpair_zPos hφ, lpair_zPos hφ]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  simp only [outZ, k.2, ↓reduceDIte]
  have hz : ¬ IsXPos (zIdx (a' := a') (z := z) k.1 k.2) := by
    unfold IsXPos; simp only [zIdx]; omega
  have e : p.gam (fun k => diagActAdj p.rows ψ (Sum.inl k)) (fun _ => 0) (zIdx k.1 k.2) =
      diagAct p.rows (diagActAdj p.rows ψ) (zIdx k.1 k.2) := by
    rw [ChartPoint.gam, diagAct, diagAct, p.rows_zIdx]; rfl
  rw [e, diagAct_diagActAdj, kForm, hψ _ hz, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases outIdx_cases j with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · have hlt : ¬ zIdx (a' := a') (z := z) k.1 k.2 < yIdx m hm :=
      not_lt.mpr (Fin.le_def.mpr (by simp only [zIdx, yIdx]; omega))
    rw [diagBlock_inl_inr p.rows (p.rows_zIdx k.1 k.2) (p.rows_yIdx m hm)]
    simp only [hlt, ↓reduceIte]
  · have hx : ¬ IsXPos (tIdx (a := a) (a' := a') (z := z) m hm) := by
      unfold IsXPos; simp only [tIdx]; omega
    rw [hψ _ hx, diagBlock_zero]; simp
  · have hx : ¬ IsXPos (zIdx (a' := a') (z := z) m hm) := by
      unfold IsXPos; simp only [zIdx]; omega
    rw [hψ _ hx, diagBlock_zero]; simp
  · have hlt : zIdx (a' := a') (z := z) k.1 k.2 < xIdx m hm :=
      Fin.lt_def.mpr (by simp only [zIdx, xIdx]; omega)
    simp only [hlt, ↓reduceIte]

namespace IsDiff

section Field

variable {K : Type*} [Field K] {p : ChartPoint K n h a a' z}
  {D : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) →
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}

/-- **The mixed blocks** (the differential identity): for `φ` supported on `ζ` and `ψ` supported
on `x, y`, `⟨φ, D R_g D* ψ⟩ = ⟨φ, 𝒦 ψ⟩`. -/
theorem form_mixed (hD : IsDiff p D) (hpair : PairTangentIso p) (hupper : UpperTangentIso p)
    (hcover : ChartTangentCover p) {φ ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K}
    (hφ : SupportedOn IsZPos φ) (hψ : SupportedOn IsXPos ψ) :
    hD.form φ ψ = lpair φ (kForm p.rows ψ) := by
  obtain ⟨gBi, h1, h2⟩ := factorProd_exists_inv (insertionWord a') (scanChoices a' z) p.y
  have hBi : gBi * p.gB = 1 := h1
  have hBi' : p.gB * gBi = 1 := h2
  obtain ⟨gAi, h3, h4⟩ := factorProd_exists_inv (insertionWord a) (scanChoices a z) p.x
  have hAi : gAi * p.gA = 1 := h3
  have hAi' : p.gA * gAi = 1 := h4
  obtain ⟨η, rψ, sψ⟩ := hD.exists_rep_pair hpair hψ hBi
  obtain ⟨ηφ, rφ⟩ := hD.exists_rep φ
  rw [← hD.form_eq rφ rψ, rφ _ (isLowerTri_targetForm p.lower _)]
  set L := p.T * η with hL
  set l : Fin n → Matrix (Fin h) (Fin h) K := fun k => L k k with hldef
  set A := diagonal l * p.T - p.T * diagonal (fun _ => (0 : Matrix (Fin h) (Fin h) K)) with hA
  set δ := projGt L * p.T - p.T * projGt (η * p.T) with hδ
  have hGe : projGe L = diagonal l + projGt L := by
    ext i j : 1
    simp only [projGe_apply, Matrix.add_apply, projGt_apply, diagonal_apply, hldef]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.le, hij.ne]
    · simp
    · simp [not_le.mpr hij, not_lt.mpr hij.le, hij.ne']
  have hsplit : targetForm p.T η = (1 : K) • A + δ := by
    rw [targetForm, ← hL, hGe, hA, hδ, diagonal_zero, Matrix.mul_zero, sub_zero, one_smul,
      Matrix.add_mul]
    abel
  have hlA : IsLowerTri A := isLowerTri_diag_action (p := p) l _
  have hlδ : IsLowerTri δ := by
    have e : δ = (-1 : K) • A + targetForm p.T η := by rw [hsplit]; simp
    rw [e]; exact isLowerTri_lincomb (-1) hlA (isLowerTri_targetForm p.lower η)
  have eA : D A = p.gam l fun _ => 0 := hD.gam l _
  rw [hsplit, hD.lincomb 1 hlA hlδ, eA]
  simp only [one_smul]
  rw [show (fun i => p.gam l (fun _ => 0) i + D δ i) = p.gam l (fun _ => 0) + D δ from rfl,
    lpair_add_right]
  -- the `ζ`-part of `D δ` vanishes
  have hz : lpair φ (D δ) = 0 := by
    have hN : IsUpper (projGt L) := fun r c hcr => by simp [projGt_apply, not_lt.mpr hcr.le]
    have hNs : IsStrictUpperTri (projGt L) := fun i j hji => by
      simp [projGt_apply, not_lt.mpr hji]
    have hRs : IsStrictUpperTri (projGt (η * p.T)) := fun i j hji => by
      simp [projGt_apply, not_lt.mpr hji]
    have hδV : IsStrictUpperTri (-(p.V * projGt (η * p.T))) := fun i j hji => by
      rw [Matrix.neg_apply, (p.upper_V.1.mul_strict hRs) i j hji, neg_zero]
    have eF : δ = projGt L * p.U * permBlock Fin.revPerm * p.τ * p.V +
        p.U * permBlock Fin.revPerm * 0 * p.V +
        p.U * permBlock Fin.revPerm * p.τ * -(p.V * projGt (η * p.T)) := by
      rw [hδ, p.factor]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg, Matrix.mul_assoc,
        sub_eq_add_neg]
    obtain ⟨-, hzp⟩ := (hD.tangent δ hlδ).xz_parts hupper hN (hNs.mul_upper p.upper_U.1)
      (d := 0) (fun _ _ _ => rfl) hδV eF
    have hT : p.T = p.gA * p.b * gBi := by
      rw [← Matrix.mul_one p.T, ← hBi', ← Matrix.mul_assoc, p.pair]
    have hS : gAi * L * p.gA = p.b * (gBi * η * p.gA) := by
      rw [hL, hT]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gAi, hAi, Matrix.one_mul]
    have hβ : IsUpper (gAi * L * p.gA) := by
      rw [hS]; exact (p.borel_b.1.mul_strict sψ).isUpper
    have hlow : IsLowerTri (-projLe L) := fun i j hij => by simp [projLe_apply, not_le.mpr hij]
    have ecov : projGt L * p.gA = -projLe L * p.gA + p.gA * (gAi * L * p.gA) := by
      rw [show p.gA * (gAi * L * p.gA) = L * p.gA by
        simp only [← Matrix.mul_assoc, hAi', Matrix.one_mul]]
      rw [show L * p.gA = projLe L * p.gA + projGt L * p.gA by
        rw [← Matrix.add_mul, projLe_add_projGt], Matrix.neg_mul]
      abel
    obtain ⟨ξx, β', hβ', ec⟩ := hcover _ _ _ hN hlow hβ ecov
    have hs : upperSol p hupper (projGt L) = (ξx, 0) := upperSol_eq hupper hN ⟨β', hβ', by
      unfold UpperRel
      simp only [extendZero_zero, chartDiff_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      exact ec⟩
    rw [lpair_zPos hφ, hzp, hs]
    simp [extendZero]
  have hl : l = fun k => diagActAdj p.rows ψ (Sum.inl k) := by
    funext k; rw [hD.diagActAdj_eq rψ]; rfl
  rw [hz, add_zero, hl, lpair_gam_zeta p hφ hψ]

end Field

end IsDiff

end Counting
