module

public import SchubertCounting.Paper.CountingTriangleLatticeIndices
public import SchubertCounting.Paper.CountingCyclicReadChart
public import SchubertCounting.Paper.CountingSpanChartIndependent

/-! # Algebraic descent of the opposite factors and of the third chart -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {n : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Elimination and uniqueness keep the opposite factors in any field containing the
entries of the target. -/
theorem IsFactor.entries_mem_intermediate
    {g U Λ V : Matrix (Fin n) (Fin n) K} (h : IsFactor g U Λ V)
    {E : IntermediateField k K} (hg : ∀ i j, g i j ∈ E) :
    (∀ i j, U i j ∈ E) ∧ (∀ i j, Λ i j ∈ E) ∧ (∀ i j, V i j ∈ E) := by
  let g₀ : Matrix (Fin n) (Fin n) E := fun i j => ⟨g i j, hg i j⟩
  let f := E.val.toRingHom
  have he : g₀.map f = g := by ext i j; rfl
  have hB := h.2.1.inUpperBorel.mul h.2.2.1.inUpperBorel
  have hm (j) (hj : j ≤ n) : bottomLeftMinor g₀ j hj ≠ 0 := by
    intro hz
    have hDet := bottomLeftMinor_ne_zero h.1 hB.1 (fun i => (hB.2 i).ne_zero) j hj
    rw [← mul_eq_upperUni_mul_permBlock h.2.2.2, ← he, bottomLeftMinor_eq,
      blMinor_map, ← bottomLeftMinor_eq g₀ j hj, hz, map_zero] at hDet
    exact hDet rfl
  obtain ⟨U₀, Λ₀, V₀, h₀⟩ := exists_thirdFlag_factor g₀ hm
  have h₁ := IsFactor.map f (show IsFactor g₀ U₀ Λ₀ V₀ from h₀)
  rw [he] at h₁
  obtain ⟨hu, hΛ, hv⟩ := h.unique h₁
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [hu]
    exact (U₀ i j).property
  · rw [hΛ]
    exact (Λ₀ i j).property
  · rw [hv]
    exact (V₀ i j).property

/-- Inverting a square matrix that is a unit preserves membership of its entries
in an intermediate field. -/
theorem ringInverse_entries_mem_intermediate {A : Matrix (Fin n) (Fin n) K}
    {E : IntermediateField k K} (hA : IsUnit A) (hm : ∀ i j, A i j ∈ E) :
    ∀ i j, Ring.inverse A i j ∈ E := by
  let A₀ : Matrix (Fin n) (Fin n) E := fun i j => ⟨A i j, hm i j⟩
  let f := E.val.toRingHom
  have he : A₀.map f = A := by ext i j; rfl
  have hdet : (A₀.map f).det ≠ 0 := by
    rw [he]
    exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hdet₀ : A₀.det ≠ 0 := by
    intro hz
    change (f.mapMatrix A₀).det ≠ 0 at hdet
    rw [← f.map_det, hz, map_zero] at hdet
    exact hdet rfl
  have hA₀ := (Matrix.isUnit_iff_isUnit_det A₀).mpr hdet₀.isUnit
  have hinv := ringInverse_map f hA₀
  rw [he] at hinv
  intro i j
  rw [hinv]
  exact (Ring.inverse A₀ i j).property

private theorem matrix_entries_mul {E : IntermediateField k K} {X Y : Matrix (Fin n) (Fin n) K}
    (hX : ∀ i j, X i j ∈ E) (hY : ∀ i j, Y i j ∈ E) : ∀ i j, (X * Y) i j ∈ E := by
  intro i j
  rw [Matrix.mul_apply]
  exact E.sum_mem fun l _ => E.mul_mem (hX i l) (hY l j)

/-- Reading a descent-free path over a smaller field places every omitted chart
coefficient in that field. -/
theorem DeodharPath.omissionCoeffs_mem_intermediate {a z : Equiv.Perm (Fin n)}
    (p : DeodharPath K a z) (hd : p.steps.count .down = 0)
    {E : IntermediateField k K} {F C : Matrix (Fin n) (Fin n) K}
    (hF : ∀ i j, F i j ∈ E) (hC : InUpperBorel C) (he : F = p.repr * C) :
    ∀ t ∈ omissionCoeffs p.steps p.coeff, t ∈ E := by
  have hz := bruhatLE_of_inRichardson p.inRichardson
  let x (j : Fin (paramCount a z)) := p.coeff j
  have hlen : (omissionCoeffs p.steps p.coeff).length = paramCount a z := by
    rw [length_omissionCoeffs]
    simpa [deodharCount, hd] using p.count_eq_paramCount hz hd
  have hx (j : Fin (paramCount a z)) : IsUnit (x j) := by
    have hj : (j : ℕ) < deodharCount p.steps := by rw [p.count_eq_paramCount hz hd]; exact j.isLt
    exact (omissionCoeffs_ne_zero p.staysNe (mem_omissionCoeffs_of_no_down hd j hj)).isUnit
  have hRep : p.repr = chartMatrix a z (extendParams x) := by
    rw [p.repr_eq_chart hd]
    exact chartMatrix_congr' hz fun j hj => by simp [extendParams, x, hj]
  let F₀ : Matrix (Fin n) (Fin n) E := fun i j => ⟨F i j, hF i j⟩
  have hF₀ : F₀.map E.val.toRingHom = F := by ext i j; rfl
  have hChart : F₀.map E.val.toRingHom = chartMatrix a z (extendParams x) * C :=
    hF₀.trans (he.trans (congrArg (fun M => M * C) hRep))
  intro t ht
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
  let j' : Fin (paramCount a z) := Fin.cast hlen j
  have hRead := readPar_of_field_map E.val.toRingHom hz (isUnit_extendParams hx) hC hChart j'
  have hValue : extendParams x j'.val = t := by
    rw [extendParams, dite_eq_left j'.isLt, ← hj, List.get_eq_getElem,
      getElem_omissionCoeffs_no_down hd]
    rfl
  rw [hValue] at hRead
  rw [← hRead]
  exact (readPar E hz F₀ j').property

variable {m : ℕ} {Γ W : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup W] [Module ℚ W]

/-- The third chart parameters lie in the solution field, while the opposite diagonal
already lies in the target field. -/
theorem ThreeFlagSpanData.third_omissions_mem
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ W} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (D : ThreeFlagSpanData ν ψ u v w g F G)
    {E₀ E : IntermediateField k K} (hE : E₀ ≤ E) (hg : ∀ i j, g i j ∈ E₀)
    (hF : ∀ i j, D.firstPath.repr i j ∈ E) :
    (∀ t ∈ omissionCoeffs D.thirdPath.steps D.thirdPath.coeff, t ∈ E) ∧
      ∀ i, D.target.diagonal.val i i ∈ E₀ := by
  let A := D.target
  have hFac : IsFactor g A.left.val A.diagonal.val A.right.val :=
    ⟨A.leftUni, A.diagUnit, A.rightUni, A.target_eq.symm.trans (congrArg Units.val A.matrix_eq)⟩
  obtain ⟨hU, hΛ, _⟩ := hFac.entries_mem_intermediate hg
  have hUinv : ∀ i j, A.left.inv i j ∈ E₀ := by
    intro i j
    have hInv := ringInverse_entries_mem_intermediate A.left.isUnit hU i j
    rw [Ring.inverse_unit A.left] at hInv
    exact hInv
  let H := A.left.inv * D.firstPath.repr
  have hH : ∀ i j, H i j ∈ E :=
    matrix_entries_mul (fun i j => hE (hUinv i j)) hF
  have hrep : H = D.thirdPath.repr * D.thirdRight := by
    change A.left.inv * D.firstPath.repr = _
    rw [← D.third_eq, ← Matrix.mul_assoc, A.left.inv_val, Matrix.one_mul]
  exact ⟨D.thirdPath.omissionCoeffs_mem_intermediate D.third_stays hH D.thirdRightBorel hrep,
    fun i => hΛ i i⟩

end Counting
