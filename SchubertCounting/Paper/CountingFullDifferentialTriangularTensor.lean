module

public import SchubertCounting.Paper.CountingSpanChartTensorMatrix

/-! # Integral unitriangular coefficient matrices for logarithmic tensors -/

@[expose] public section

namespace Counting.FullDifferential

open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The tensor with transposed integer coefficients in a specified vector list. -/
noncomputable def logTensorMatrix {ι : Type*} [Fintype ι] (p : ι → V) (A : ι → ι → ℤ) :
    V ⊗[R] V :=
  ∑ i, ∑ j, (A j i : R) • (p i ⊗ₜ[R] p j)

/-- Each appended vector pairs with itself plus an integer combination of earlier vectors. -/
inductive LogTriangularTensor : List V → (V ⊗[R] V) → Prop
  | nil : LogTriangularTensor [] 0
  | snoc {p : List V} {t : V ⊗[R] V} {u v : V} :
    LogTriangularTensor p t → u ∈ chartIntegralSpan p →
      LogTriangularTensor (p ++ [v]) (t + v ⊗ₜ[R] v + v ⊗ₜ[R] u)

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
private theorem logTensorMatrix_snoc {n : ℕ} (p : Fin n → V) (v : V)
    (A : Fin n → Fin n → ℤ) (c : Fin n → ℤ) :
    logTensorMatrix (R := R) (Fin.snoc p v) (chartCoefficientSnoc A c) =
      logTensorMatrix p A + v ⊗ₜ[R] v +
        v ⊗ₜ[R] (∑ i, c i • p i) := by
  simp [logTensorMatrix, Fin.sum_univ_castSucc (n := n), chartCoefficientSnoc,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul, add_assoc]
  exact add_comm _ _

omit [AddCommGroup V] [Module R V] in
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
theorem LogTriangularTensor.exists_coefficientMatrix {p : List V} {t : V ⊗[R] V}
    (ht : LogTriangularTensor p t) :
    ∃ A : Fin p.length → Fin p.length → ℤ, (∀ i j, j < i → A i j = 0) ∧
      (∀ i, A i i = 1) ∧ t = logTensorMatrix (R := R) p.get A := by
  induction ht with
  | nil =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp [logTensorMatrix]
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
    have he : logTensorMatrix (R := R) (p ++ [v]).get C =
        logTensorMatrix (Fin.snoc p.get v) (chartCoefficientSnoc A c) := by
      unfold logTensorMatrix
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      rw [hget i, hget j]
    refine ⟨C, fun i j hij => chartCoefficientSnoc_upper c hAu _ _ hij,
      fun i => chartCoefficientSnoc_diag c hAd (e i), ?_⟩
    rw [he, logTensorMatrix_snoc, hc, hAt]

end Counting.FullDifferential
