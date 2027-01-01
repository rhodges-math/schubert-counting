module

public import SchubertCounting.Paper.CountingSpanChartTensor

/-! # The integer matrix of a triangular chart tensor -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- An upper unitriangular extension by one last column. -/
private def chartCoefficientSnoc {n : ℕ} (A : Fin n → Fin n → ℤ) (c : Fin n → ℤ)
    (i j : Fin (n + 1)) : ℤ :=
  Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i => Fin.lastCases (c i) (A i) j) i

/-- The coefficient extension remains upper triangular. -/
private theorem chartCoefficientSnoc_upper {n : ℕ} {A : Fin n → Fin n → ℤ} (c : Fin n → ℤ)
    (hA : ∀ i j, j < i → A i j = 0) :
    ∀ i j, j < i → chartCoefficientSnoc A c i j = 0 := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · intro j
    refine Fin.lastCases (fun h => (lt_irrefl _ h).elim) (fun j _ => ?_) j
    simp [chartCoefficientSnoc]
  · intro i j
    refine Fin.lastCases (fun h => (not_lt_of_ge (Fin.castSucc_lt_last i).le h).elim) ?_ j
    intro j h
    simpa [chartCoefficientSnoc] using hA i j (by exact h)

/-- The coefficient extension keeps every diagonal entry equal to one. -/
private theorem chartCoefficientSnoc_diag {n : ℕ} {A : Fin n → Fin n → ℤ} (c : Fin n → ℤ)
    (hA : ∀ i, A i i = 1) :
    ∀ i, chartCoefficientSnoc A c i i = 1 := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [chartCoefficientSnoc]
  · simpa [chartCoefficientSnoc] using hA j

/-- Expanding the new last column gives the previous tensor, its new square and its cross term. -/
private theorem rowTensorMatrix_snoc {n : ℕ} (p : Fin n → V) (v : V)
    (A : Fin n → Fin n → ℤ) (c : Fin n → ℤ) :
    rowTensorMatrix (Fin.snoc p v) (fun i j => (chartCoefficientSnoc A c i j : ℚ)) =
      rowTensorMatrix p (fun i j => (A i j : ℚ)) + v ⊗ₜ[ℚ] v +
        (∑ i, c i • p i) ⊗ₜ[ℚ] v := by
  simp [rowTensorMatrix, Fin.sum_univ_castSucc (n := n), chartCoefficientSnoc,
    Finset.sum_add_distrib, TensorProduct.sum_tmul, TensorProduct.smul_tmul',
    Int.cast_smul_eq_zsmul, add_right_comm]

omit [AddCommGroup V] [Module ℚ V] in
/-- The values after appending an omission are the finite vector with one new last coordinate. -/
private theorem list_get_snoc (p : List V) (v : V) (i : Fin ((p ++ [v]).length)) :
    (p ++ [v]).get i =
      Fin.snoc (α := fun _ : Fin (p.length + 1) => V) p.get v (Fin.cast (by simp) i) := by
  let e : Fin ((p ++ [v]).length) ≃ Fin (p.length + 1) := finCongr (by simp)
  have hx : Fin.cast (by simp : (p ++ [v]).length = p.length + 1) i = e i := rfl
  rw [hx]
  generalize he : e i = j
  have hi : i.val = j.val := by rw [← he]; rfl
  refine Fin.lastCases ?_ (fun k => ?_) j hi
  · intro hv
    change (p ++ [v])[i.val] = _
    have hv' : p.length = i.val := hv.symm
    rw [List.getElem_append_right hv'.le, List.getElem_singleton, Fin.snoc_last]
  · intro hk
    change (p ++ [v])[i.val] = _
    have hk' : i.val < p.length := hk ▸ k.isLt
    rw [List.getElem_append_left hk', Fin.snoc_castSucc]
    congr 1

/-- The accumulated tensor has an upper unitriangular matrix with integer entries. -/
theorem ChartTriangularTensor.exists_coefficientMatrix {p : List V} {t : V ⊗[ℚ] V}
    (ht : ChartTriangularTensor p t) :
    ∃ A : Fin p.length → Fin p.length → ℤ, (∀ i j, j < i → A i j = 0) ∧
      (∀ i, A i i = 1) ∧ t = rowTensorMatrix p.get (fun i j => (A i j : ℚ)) := by
  induction ht with
  | nil =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp [rowTensorMatrix]
  | @snoc p t u v ht hu ih =>
    obtain ⟨A, hAu, hAd, hAt⟩ := ih
    have hr : Set.range p.get = {v | v ∈ p} := Set.ext fun _ => List.mem_iff_get.symm
    have hm : u ∈ Submodule.span ℤ (Set.range p.get) := by
      change u ∈ (Submodule.span ℤ (Set.range p.get)).toAddSubgroup
      rw [Submodule.span_int_eq_addSubgroupClosure, hr]
      exact hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
    let e : Fin ((p ++ [v]).length) ≃ Fin (p.length + 1) := finCongr (by simp)
    let C (i j : Fin ((p ++ [v]).length)) := chartCoefficientSnoc A c (e i) (e j)
    have hget (i : Fin ((p ++ [v]).length)) : (p ++ [v]).get i =
        Fin.snoc (α := fun _ : Fin (p.length + 1) => V) p.get v (e i) :=
      list_get_snoc p v i
    have he : rowTensorMatrix (p ++ [v]).get (fun i j => (C i j : ℚ)) =
        rowTensorMatrix (Fin.snoc p.get v) (fun i j => (chartCoefficientSnoc A c i j : ℚ)) := by
      unfold rowTensorMatrix
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      rw [hget i, hget j]
    refine ⟨C, fun i j hij => chartCoefficientSnoc_upper c hAu _ _ hij,
      fun i => chartCoefficientSnoc_diag c hAd (e i), ?_⟩
    rw [he, rowTensorMatrix_snoc, hc, hAt]

/-- Independent omission values are recovered by contracting their triangular tensor. -/
theorem ChartTriangularTensor.values_mem {p : List V} {t : V ⊗[ℚ] V}
    (ht : ChartTriangularTensor p t) (hp : LinearIndependent ℚ p.get)
    {S : Submodule ℚ V} (hm : t ∈ rowTensorSpan S) {v : V} (hv : v ∈ p) :
    v ∈ S := by
  obtain ⟨A, hAu, hAd, rfl⟩ := ht.exists_coefficientMatrix
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  exact mem_of_unitriangular_tensor hp (fun i j h => by rw [hAu i j h, Int.cast_zero])
    (fun i => by rw [hAd, Int.cast_one]) hm i

end Counting
