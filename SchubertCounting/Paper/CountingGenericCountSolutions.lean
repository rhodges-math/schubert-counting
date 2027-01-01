module

public import SchubertCounting.Paper.CountingGenericCountCells

/-!
# Solutions of (2.7) from points of the intersection, and back

Fix `k` upper unitriangular, `b₁, b₂ ∈ B⁺` and a lower triangular `T` with nonzero diagonal, and
the pair `(g, h) = (k T b₁, k P_{w₀} b₂)`. Write `z = w₀ w`.
* `isPairSolution_of_cell`: a point `P = X(x) E•` of `X_{w₀u} ∩ g X_{w₀v} ∩ h X_w` in the open
  cells gives the solution `F = k⁻¹ X(x)`, `G = T⁻¹ F` of (2.7) at `T`. Indeed
  `F E• = P_{w₀} b₂ X_w(ζ) E• ∈ B⁻ P_z E•` because `h ∈ k P_{w₀} B⁺`.
* `mem_intersection_of_solution`: a solution `(F, G)` gives the point `k F E•`.
-/

@[expose] public section

namespace Counting

open Matrix FlagVarieties SchubertIntersections

variable {n : ℕ} {a a' w z : Equiv.Perm (Fin n)} {k kinv T Ti b₁ b₂ : Matrix (Fin n) (Fin n) ℂ}

/-- **A point in the open cells gives a solution of (2.7)** (proof of Proposition 2.6). -/
theorem isPairSolution_of_cell (hz : z = Fin.revPerm * w) (hki : InUpperBorel kinv)
    (hkk : kinv * k = 1) (hTi : ∀ r c : Fin n, r < c → Ti r c = 0) (hTid : ∀ j, Ti j j ≠ 0)
    (hTT : Ti * T = 1) (hTT' : T * Ti = 1) (hb₁ : InUpperBorel b₁) (hb₂ : InUpperBorel b₂)
    {x : CellIndex a → ℂ} {y : CellIndex a' → ℂ} {ζ : CellIndex w → ℂ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ} (hB₁ : InUpperBorel B₁) (hB₂ : InUpperBorel B₂)
    (hG : k * T * b₁ * cellMatrix a' y = cellMatrix a x * B₁)
    (hH : k * permBlock Fin.revPerm * b₂ * cellMatrix w ζ = cellMatrix a x * B₂) :
    IsPairSolution a a' z T (kinv * cellMatrix a x) (Ti * (kinv * cellMatrix a x)) := by
  obtain ⟨B₁i, hB₁i, -, hB₁2⟩ := hB₁.exists_inv
  obtain ⟨B₂i, hB₂i, -, hB₂2⟩ := hB₂.exists_inv
  have hU := hb₂.mul (cellUpper_inUpperBorel w ζ)
  have hML := isLower_rev_conj hU.1
  set P₀ : Matrix (Fin n) (Fin n) ℂ := permBlock Fin.revPerm
  have hMa₂ : k * P₀ * b₂ * cellMatrix w ζ * B₂i = cellMatrix a x := by
    rw [hH, Matrix.mul_assoc, hB₂2, Matrix.mul_one]
  have hMa₁ : k * T * b₁ * cellMatrix a' y * B₁i = cellMatrix a x := by
    rw [hG, Matrix.mul_assoc, hB₁2, Matrix.mul_one]
  set M := P₀ * (b₂ * cellUpper w ζ) * P₀
  have hMd : ∀ j, M j j ≠ 0 := fun j => by rw [hML.2 j]; exact (hU.2 _).ne_zero
  have hPP : P₀ * P₀ = 1 := permBlock_rev_mul_self
  have hFl : kinv * cellMatrix a x = M * permBlock z * B₂i := by
    rw [← hMa₂, hz, ← permBlock_mul, cellMatrix_eq]
    simp only [M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kinv k, hkk, Matrix.one_mul, ← Matrix.mul_assoc P₀ P₀, hPP,
      Matrix.one_mul]
  have hGl : Ti * (kinv * cellMatrix a x) = b₁ * cellUpper a' y * permBlock a' * B₁i := by
    rw [← hMa₁, cellMatrix_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kinv k, hkk, Matrix.one_mul, ← Matrix.mul_assoc Ti T, hTT,
      Matrix.one_mul]
  refine ⟨⟨⟨kinv * cellUpper a x, 1, hki.mul (cellUpper_inUpperBorel a x), inUpperBorel_one,
    ?_⟩, ?_⟩, ⟨⟨b₁ * cellUpper a' y, B₁i, hb₁.mul (cellUpper_inUpperBorel a' y), hB₁i, hGl⟩,
    ?_⟩, 1, inUpperBorel_one, ?_⟩
  · rw [cellMatrix_eq, Matrix.mul_one, Matrix.mul_assoc]
  · rw [hFl]; exact inLowerOrbit_of_lower hML.1 hMd z hB₂i
  · rw [hFl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact inLowerOrbit_of_lower (lower_mul hTi hML.1)
      (fun j => by rw [lower_mul_diag hTi hML.1]; exact mul_ne_zero (hTid j) (hMd j)) z hB₂i
  · rw [Matrix.mul_one, ← Matrix.mul_assoc, hTT', Matrix.one_mul]

/-- **A solution of (2.7) gives a point of the intersection**: `k F E•` lies in
`X_{w₀u} ∩ g X_{w₀v} ∩ h X_w`. -/
theorem mem_intersection_of_solution (hz : z = Fin.revPerm * w) (hk : IsUpperUni k)
    (hkk : kinv * k = 1) (hTT : Ti * T = 1) (hb₁ : InUpperBorel b₁) (hb₂ : InUpperBorel b₂)
    {G H : GL (Fin n) ℂ} (hG : (G : Matrix (Fin n) (Fin n) ℂ) = k * T * b₁)
    (hH : (H : Matrix (Fin n) (Fin n) ℂ) = k * permBlock Fin.revPerm * b₂)
    {F Gm : Matrix (Fin n) (Fin n) ℂ} (hs : IsPairSolution a a' z T F Gm)
    (hkF : IsUnit (k * F).det) :
    matrixFlag (k * F) hkF ∈ schubertIntersectionSet a a' w (G, H) := by
  obtain ⟨⟨⟨c₁, c₂, hc₁, hc₂, hF⟩, ⟨X, c, hX, hc, hFX⟩⟩, ⟨⟨d₁, d₂, hd₁, hd₂, hGm⟩, -⟩, b, hb,
    hFG⟩ := hs
  obtain ⟨b₁i, hb₁i, hb₁1, -⟩ := hb₁.exists_inv
  obtain ⟨b₂i, hb₂i, hb₂1, -⟩ := hb₂.exists_inv
  set P₀ : Matrix (Fin n) (Fin n) ℂ := permBlock Fin.revPerm
  have hPP : P₀ * P₀ = 1 := permBlock_rev_mul_self
  have hl₁ : b₁i * Ti * kinv * (k * T * b₁) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kinv k, hkk, Matrix.one_mul, ← Matrix.mul_assoc Ti T, hTT,
      Matrix.one_mul, hb₁1]
  have hl₂ : b₂i * P₀ * kinv * (k * P₀ * b₂) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kinv k, hkk, Matrix.one_mul, ← Matrix.mul_assoc P₀ P₀, hPP,
      Matrix.one_mul, hb₂1]
  have hu : ∀ A : GL (Fin n) ℂ, IsUnit ((A : Matrix (Fin n) (Fin n) ℂ) * (k * F)).det :=
    fun A => by
      rw [det_mul]; exact ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).mul hkF
  refine ⟨matrixFlag_mem_schubertSet hkF ⟨k * c₁, c₂, hk.inUpperBorel.mul hc₁, hc₂, by
    rw [hF]; simp only [Matrix.mul_assoc]⟩, ?_, ?_⟩
  · change flagTransport n (G⁻¹, matrixFlag (k * F) hkF) ∈ schubertSet a'
    rw [flagTransport_matrixFlag G⁻¹ hkF (hu G⁻¹)]
    refine matrixFlag_mem_schubertSet _ ⟨b₁i * d₁, d₂ * b, hb₁i.mul hd₁, hd₂.mul hb, ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_inv, hG, inv_eq_left_inv hl₁, hFG, hGm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kinv k, hkk, Matrix.one_mul, ← Matrix.mul_assoc Ti T, hTT,
      Matrix.one_mul]
  · change flagTransport n (H⁻¹, matrixFlag (k * F) hkF) ∈ schubertSet w
    rw [flagTransport_matrixFlag H⁻¹ hkF (hu H⁻¹)]
    have hXU := isUpper_rev_conj hX.1
    refine matrixFlag_mem_schubertSet _ ⟨b₂i * (P₀ * X * P₀), c,
      hb₂i.mul ⟨hXU.1, fun j => by rw [hXU.2 j, hX.2]; exact isUnit_one⟩, hc, ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_inv, hH, inv_eq_left_inv hl₂, hFX, hz, ← permBlock_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kinv k, hkk, Matrix.one_mul]

end Counting
