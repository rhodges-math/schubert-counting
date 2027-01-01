module

public import SchubertCounting.Paper.CountingGenericCountField
public import SchubertCounting.Paper.CountingGenericCountLength
public import SchubertCounting.Paper.CountingGenericCountOrbits
public import SchubertCounting.SchubertIntersections.Coefficient
public import SchubertCounting.SchubertIntersections.CellNormalForm

/-!
# Points of the intersection and solutions of (2.7)

For the normalized pair `(g, h) = (k T b₁, k P_{w₀} b₂)` of `CountingGenericCountField`, the points
`P` of `X_{w₀u} ∩ g X_{w₀v} ∩ h X_w` in the copied intersection library correspond to the
solutions of (2.7) at `T`: `F = k⁻¹ P`, `G = T⁻¹ F`. Here `P_{w₀} X_w = X^{w₀w}` is the third
variety of the proof of Proposition 2.6, and the left factor `k ∈ B⁺` preserves the first one.
* `matrixFlag_mem_schubertSet`: `b P_σ c E•` lies in `X_σ`.
* `exists_cell_data`: a point in the open cells (the library's regular coordinates) has cell
  representatives related by `g` and `h`.
* `isPairSolution_of_cell`: such a point gives a solution of (2.7) at `T`.
* `mem_intersection_of_solution`: a solution of (2.7) at `T` gives a point `k F E•`.
-/

@[expose] public section

namespace Counting

open Matrix FlagVarieties SchubertIntersections

variable {n : ℕ}

/-- Upper triangular matrices of `B⁺` have unit determinant. -/
theorem InUpperBorel.isUnit_det {b : Matrix (Fin n) (Fin n) ℂ} (hb : InUpperBorel b) :
    IsUnit b.det := by
  rw [det_of_isUpperTriangular (by intro r c h; exact hb.1 r c h)]
  exact IsUnit.prod_univ_iff.2 hb.2

/-- Invertible upper triangular matrices lie in `B⁺`. -/
theorem inUpperBorel_of_isUpperTriangular {b : Matrix (Fin n) (Fin n) ℂ}
    (hb : b.IsUpperTriangular) (hd : IsUnit b.det) : InUpperBorel b :=
  ⟨fun _ _ h => hb h, fun k => isUnit_diag_upper hb hd k⟩

/-- **`b P_σ c E•` lies in the Schubert variety `X_σ`** for `b, c ∈ B⁺`. -/
theorem matrixFlag_mem_schubertSet {σ : Equiv.Perm (Fin n)} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M.det)
    (h : ∃ b c : Matrix (Fin n) (Fin n) ℂ, InUpperBorel b ∧ InUpperBorel c ∧
      M = b * permBlock σ * c) : matrixFlag M hM ∈ schubertSet σ := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  have hbp : IsUnit (b * permBlock σ).det := isUnit_of_mul_isUnit_left (by rwa [← det_mul])
  rw [matrixFlag_mul_of_upper (b * permBlock σ) c hbp hM hc.isUnit_det
    (by intro r c h; exact hc.1 r c h)]
  obtain ⟨x, hx, -⟩ := exists_cellFlag_eq_matrixFlag_upper_perm σ (b := b)
    (by intro r c h; exact hb.1 r c h) hb.isUnit_det (hgb := hbp)
  have hx' : matrixFlag (b * permBlock σ) hbp = cellFlag σ x := hx.symm
  rw [hx']
  exact cellFlag_mem_schubertSet σ x

/-- Transporting a matrix flag by `G` multiplies its frame by `G`. -/
theorem flagTransport_matrixFlag (G : GL (Fin n) ℂ) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M.det) (h' : IsUnit ((G : Matrix (Fin n) (Fin n) ℂ) * M).det) :
    flagTransport n (G, matrixFlag M hM) = matrixFlag ((G : Matrix (Fin n) (Fin n) ℂ) * M) h' :=
  matrixFlag_transport M (G : Matrix (Fin n) (Fin n) ℂ) hM h' _ rfl

/-- The cell matrix is `U P_σ` with `U` upper unitriangular. -/
theorem cellUpper_inUpperBorel (σ : Equiv.Perm (Fin n)) (x : CellIndex σ → ℂ) :
    InUpperBorel (cellUpper σ x) :=
  ⟨fun r c h => cellUpper_isUpperTriangular σ x h,
    fun k => by rw [cellUpper_diag]; exact isUnit_one⟩

/-- `cellMatrix σ x = U P_σ`. -/
theorem cellMatrix_eq (σ : Equiv.Perm (Fin n)) (x : CellIndex σ → ℂ) :
    cellMatrix σ x = cellUpper σ x * permBlock σ :=
  cellMatrix_eq_upper_perm σ x

/-- **Cell data of a regular point**: a point of the intersection at `(G, H)` with regular cell
coordinates has cell representatives `M₁ = X(x)`, `M₂`, `M₃` with `G M₂ = M₁ B₁` and
`H M₃ = M₁ B₂` for `B₁, B₂ ∈ B⁺`. -/
theorem exists_cell_data {u v w : Equiv.Perm (Fin n)} {hb}
    {G H : GL (Fin n) ℂ} {P : CoordinateFlag ℂ n}
    (hP : P ∈ schubertIntersectionSet u v w (G, H))
    (hcell : (⟨(P, (G, H)), hP⟩ : schubertIncidence u v w) ∈
      cellIncidenceSchubertPoint '' regularCellCoordinateSet u v w hb) :
    ∃ (x : CellIndex u → ℂ) (y : CellIndex v → ℂ) (ζ : CellIndex w → ℂ)
      (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ), InUpperBorel B₁ ∧ InUpperBorel B₂ ∧
      P = cellFlag u x ∧ (G : Matrix (Fin n) (Fin n) ℂ) * cellMatrix v y = cellMatrix u x * B₁ ∧
      (H : Matrix (Fin n) (Fin n) ℂ) * cellMatrix w ζ = cellMatrix u x * B₂ := by
  obtain ⟨cc, -, hcc⟩ := hcell
  have hv := congrArg Subtype.val hcc
  change (cellFlag u cc.first, cellIncidenceParameters cc) = (P, (G, H)) at hv
  simp only [Prod.mk.injEq, cellIncidenceParameters] at hv
  obtain ⟨hP1, hG, hH⟩ := hv
  have hB : ∀ β : UpperUnits n ℂ, InUpperBorel (β.val : Matrix (Fin n) (Fin n) ℂ) := fun β =>
    inUpperBorel_of_isUpperTriangular β.prop
      ((Matrix.isUnit_iff_isUnit_det _).mp β.val.isUnit)
  refine ⟨cc.first, cc.second, cc.third, _, _, hB cc.secondBorel, hB cc.thirdBorel, hP1.symm,
    ?_, ?_⟩
  · rw [← hG]
    change ((cellFrame u cc.first * cc.secondBorel.val * (cellFrame v cc.second)⁻¹ *
      cellFrame v cc.second : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = _
    rw [inv_mul_cancel_right]
    rfl
  · rw [← hH]
    change ((cellFrame u cc.first * cc.thirdBorel.val * (cellFrame w cc.third)⁻¹ *
      cellFrame w cc.third : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = _
    rw [inv_mul_cancel_right]
    rfl

end Counting
