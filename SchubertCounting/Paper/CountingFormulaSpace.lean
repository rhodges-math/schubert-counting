module

public import SchubertCounting.Paper.CountingFormulaSetup

/-!
# The linear space (2.10) in chart coordinates

Since `F• = X P_z E•` and `G• = Y P_z E•`, the equation `F• = g G•` says that `X⁻¹ g Y`
stabilizes `P_z E•`:
`g = X S Y⁻¹` with `S` in the space `𝒮` of (2.10). In coordinates, `g_e = (M(q) s)_e` at every
lower position, where `s` are the entries of `S` at the allowed positions (§2.6).
* `isLowerUni_shearXInv`: `X(q)⁻¹` is lower unitriangular.
* `chartSolution_iff`: a chart solution is exactly a point `q` at which the lower entries of `g`
  lie in the image of `M(q)`; the matrix `S` is then invertible because `g` is.
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ}

section Ring

variable {Q : Type*} [Ring Q]

/-- The inverse shears, read from the final scan state, are lower unitriangular. -/
theorem isLowerUni_shearListInv_scan (word : List (Fin (n - 1))) (z : Equiv.Perm (Fin n))
    (q : ℕ → Q) :
    IsLowerUni (shearListInv (backwardScan word z).1 word (backwardScan word z).2 q) := by
  induction word generalizing q with
  | nil => simpa [backwardScan, shearListInv] using isLowerUni_one
  | cons i word ih =>
    rw [backwardScan_cons, scanStep]
    split_ifs with h
    · simp only [shearListInv]
      rw [mul_assoc, adjSwap, Equiv.swap_mul_self, mul_one]
      exact ih q
    · simp only [shearListInv]
      refine (ih _).mul (isLowerUni_shear ?_ _)
      refine lt_of_le_of_ne (not_lt.mp h) fun heq => ?_
      have := congrArg Fin.val ((backwardScan word z).1.injective heq)
      simp [letterLeft, letterRight] at this

/-- **`X(q)⁻¹` is lower unitriangular** for `z ≤ a`. -/
theorem isLowerUni_shearXInv {a z : Equiv.Perm (Fin n)}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a) (q : ℕ → Q) :
    IsLowerUni (shearXInv a z q) := by
  have h := isLowerUni_shearListInv_scan (Q := Q) (insertionWord a) z q
  rwa [(insertion_shears a z hz).1] at h

/-- Products of lower triangular matrices are lower triangular. -/
theorem lower_mul {A B : Matrix (Fin n) (Fin n) Q} (hA : ∀ r c, r < c → A r c = 0)
    (hB : ∀ r c, r < c → B r c = 0) : ∀ r c, r < c → (A * B) r c = 0 := by
  intro r c hrc
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge r k with h | h
  · rw [hA r k h, zero_mul]
  · rw [hB k c (lt_of_le_of_lt h hrc), mul_zero]

/-- The diagonal of a product of lower triangular matrices. -/
theorem lower_mul_diag {A B : Matrix (Fin n) (Fin n) Q} (hA : ∀ r c, r < c → A r c = 0)
    (hB : ∀ r c, r < c → B r c = 0) (k : Fin n) : (A * B) k k = A k k * B k k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hB l k h, mul_zero]
    · rw [hA k l h, zero_mul]
  · simp

end Ring

variable {K : Type*} [Field K]

/-- The elements of `𝒮` are lower triangular. -/
theorem spaceElem_lower {z : Equiv.Perm (Fin n)} (s : AllowedPos z → K) :
    ∀ r c, r < c → spaceElem s r c = 0 := by
  intro r c hrc
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  exact absurd (h2 ▸ h1 ▸ f.1.col_le_row) (not_le.2 hrc)

/-- The elements of `𝒮` are conjugated into `B⁺`-pattern by `P_z`: `(P_z⁻¹ S P_z)_{ij} =
S_{z i, z j}` vanishes for `j < i`. -/
theorem spaceElem_perm_upper {z : Equiv.Perm (Fin n)} (s : AllowedPos z → K) (i j : Fin n)
    (hji : j < i) : spaceElem s (z i) (z j) = 0 := by
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  have := f.2
  rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  exact absurd this (not_le.2 hji)

/-- The entries of `S = ∑_f s_f E_f` at the allowed positions. -/
theorem spaceElem_apply_allowed {z : Equiv.Perm (Fin n)} (s : AllowedPos z → K)
    (f : AllowedPos z) : spaceElem s f.1.row f.1.col = s f := by
  rw [spaceElem, Finset.sum_eq_single f]
  · simp
  · intro g _ hg
    rw [ite_eq_right_iff]
    exact fun h => absurd (Subtype.ext (LowerPos.ext h.1 h.2)) hg
  · simp

/-- **The space `𝒮` of (2.10)**: a lower triangular matrix whose conjugate `P_z⁻¹ S P_z` is upper
triangular is `∑_f s_f E_f` over the allowed positions. -/
theorem eq_spaceElem {z : Equiv.Perm (Fin n)} {S : Matrix (Fin n) (Fin n) K}
    (hl : ∀ r c, r < c → S r c = 0) (hu : ∀ i j, j < i → S (z i) (z j) = 0) :
    S = spaceElem fun f : AllowedPos z => S f.1.row f.1.col := by
  ext r c
  rcases lt_or_ge r c with hrc | hcr
  · rw [hl r c hrc, spaceElem_lower _ r c hrc]
  · by_cases hz : z.symm r ≤ z.symm c
    · exact (spaceElem_apply_allowed (z := z) (fun f : AllowedPos z => S f.1.row f.1.col)
        ⟨LowerPos.mk r c hcr, hz⟩).symm
    · have h1 := hu (z.symm r) (z.symm c) (not_le.1 hz)
      have h2 := spaceElem_perm_upper (fun f : AllowedPos z => S f.1.row f.1.col)
        (z.symm r) (z.symm c) (not_le.1 hz)
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [h1, h2]

/-- **Chart solutions in coordinates** (§2.6): for `g` lower triangular with nonzero diagonal,
`q` is a chart solution iff its entries are nonzero and the lower entries of `g` lie in the
image of `M(q)`: `g_e = (M(q) s)_e` for some `s`, i.e. `g = X S Y⁻¹` with `S ∈ 𝒮`. -/
theorem chartSolution_iff {a a' z : Equiv.Perm (Fin n)}
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} (hT : ∀ r c, r < c → T r c = 0) (hTd : ∀ k, T k k ≠ 0)
    {q : Fin (numParams a a' z) → K} :
    ChartSolution a a' z T q ↔ (∀ i, q i ≠ 0) ∧ ∃ s : AllowedPos z → K, ∀ e : LowerPos n,
      T e.row e.col = (paramMatrix a a' z q *ᵥ s) e := by
  unfold ChartSolution paramMatrix
  rw [chartMatrix_eq hz, chartMatrix_eq hz']
  have hX := isLowerUni_shearX hz (xPart (paramCount a z) q)
  have hXi := isLowerUni_shearXInv hz (xPart (paramCount a z) q)
  have hY := isLowerUni_shearX hz' (yPart (paramCount a z) q)
  have hYi := isLowerUni_shearXInv hz' (yPart (paramCount a z) q)
  set X := shearX a z (xPart (paramCount a z) q)
  set Xi := shearXInv a z (xPart (paramCount a z) q)
  set Y := shearX a' z (yPart (paramCount a z) q)
  set Yi := shearXInv a' z (yPart (paramCount a z) q)
  have hXXi : X * Xi = 1 := shearX_mul_shearXInv _ _ _
  have hXiX : Xi * X = 1 := shearXInv_mul_shearX _ _ _
  have hYYi : Y * Yi = 1 := shearX_mul_shearXInv _ _ _
  have hYiY : Yi * Y = 1 := shearXInv_mul_shearX _ _ _
  constructor
  · rintro ⟨hq, b, hb, h⟩
    refine ⟨hq, fun f => (Xi * T * Y) f.1.row f.1.col, fun e => ?_⟩
    have hS : ∀ i j, (Xi * T * Y) (z i) (z j) = b i j := by
      intro i j
      have h1 : Xi * T * Y * permBlock z = permBlock z * b := by
        calc Xi * T * Y * permBlock z = Xi * (T * (Y * permBlock z)) := by
              simp only [Matrix.mul_assoc]
          _ = Xi * X * permBlock z * b := by rw [h]; simp only [Matrix.mul_assoc]
          _ = permBlock z * b := by rw [hXiX, Matrix.one_mul]
      have h2 := congrFun (congrFun h1 (z i)) j
      rwa [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_apply_apply] at h2
    have hSeq := eq_spaceElem (z := z) (lower_mul (lower_mul hXi.1 hT) hY.1)
      fun i j hji => by rw [hS]; exact hb.1 i j hji
    have hT' : T = X * (Xi * T * Y) * Yi := by
      rw [show X * (Xi * T * Y) * Yi = X * Xi * T * (Y * Yi) by simp only [Matrix.mul_assoc],
        hXXi, hYYi, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hT', hSeq]
    exact mul_spaceElem_mul_eq _ _ _ e
  · rintro ⟨hq, s, hs⟩
    have hT' : T = X * spaceElem s * Yi := by
      ext r c
      rcases lt_or_ge r c with hrc | hcr
      · rw [hT r c hrc, lower_mul (lower_mul hX.1 (spaceElem_lower s)) hYi.1 r c hrc]
      · have := hs (LowerPos.mk r c hcr)
        rw [← mul_spaceElem_mul_eq] at this
        exact this
    have hdiag : ∀ k, spaceElem s k k = T k k := by
      intro k
      rw [hT', lower_mul_diag (lower_mul hX.1 (spaceElem_lower s)) hYi.1,
        lower_mul_diag hX.1 (spaceElem_lower s), hX.2, hYi.2, one_mul, mul_one]
    refine ⟨hq, Matrix.of fun i j => spaceElem s (z i) (z j), ⟨fun i j hji => ?_, fun k => ?_⟩,
      ?_⟩
    · exact spaceElem_perm_upper s i j hji
    · simp only [Matrix.of_apply, hdiag]
      exact isUnit_iff_ne_zero.2 (hTd _)
    · ext r c
      rw [← Matrix.mul_assoc, mul_permBlock_apply, hT', Matrix.mul_assoc _ Yi, hYiY,
        Matrix.mul_one, Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_permBlock_apply, Matrix.of_apply]

end Counting
