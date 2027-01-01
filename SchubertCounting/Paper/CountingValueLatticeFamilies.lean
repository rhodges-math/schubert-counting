module

public import SchubertCounting.Paper.CountingValueLatticeTensor
public import SchubertCounting.Paper.CountingValueLatticeLabel

/-! # Index comparison for two tensor presentations in a common subspace -/

@[expose] public section

namespace Counting

open Module Matrix
open scoped TensorProduct

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]

/-- Two independent families generating the same lattice give an integral unimodular
coefficient matrix for their paired tensor. -/
theorem exists_integral_pair_matrix {p q : ι → V}
    (hp : LinearIndependent ℚ p) (hq : LinearIndependent ℚ q)
    (hL : AddSubgroup.closure (Set.range p) = AddSubgroup.closure (Set.range q)) :
    ∃ C : Matrix ι ι ℤ, C.det.natAbs = 1 ∧
      (∑ i, p i ⊗ₜ[ℚ] q i) = rowTensorMatrix p (fun i j => (C i j : ℚ)) := by
  have hcoords (j) : ∃ c : ι → ℤ, q j = ∑ i, c i • p i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (show q j ∈ Submodule.span ℤ (Set.range p) by
        change q j ∈ (Submodule.span ℤ (Set.range p)).toAddSubgroup
        rw [Submodule.span_int_eq_addSubgroupClosure, hL]
        exact AddSubgroup.subset_closure (Set.mem_range_self j)) |>.imp
    intro _ h
    exact h.symm
  choose c hc using hcoords
  let A : Matrix ι ι ℤ := fun i j => c j i
  have hdet : A.det.natAbs = 1 := by
    have h := relIndex_of_integral_matrix hp hq A hc
    rw [hL, AddSubgroup.relIndex_self] at h
    exact h.symm
  refine ⟨Aᵀ, by rwa [Matrix.det_transpose], ?_⟩
  unfold rowTensorMatrix
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ, TensorProduct.tmul_smul]
  rfl

/-- The absolute determinant of an integral matrix is unchanged by rational extension. -/
theorem abs_det_rationalCast (C : Matrix ι ι ℤ) :
    |Matrix.det (fun i j => (C i j : ℚ))| = (C.det.natAbs : ℚ) := by
  change |((Int.castRingHom ℚ).mapMatrix C).det| = _
  rw [← (Int.castRingHom ℚ).map_det]
  change |(C.det : ℚ)| = _
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  simp

/-- A pair of rationally independent lists generating the same integral lattice gives a
determinant-one-in-absolute-value matrix for their paired tensor. -/
theorem exists_unimodular_pair_matrix {p q : ι → V}
    (hp : LinearIndependent ℚ p) (hq : LinearIndependent ℚ q)
    (hL : AddSubgroup.closure (Set.range p) = AddSubgroup.closure (Set.range q)) :
    ∃ C : Matrix ι ι ℚ, |C.det| = 1 ∧
      (∑ i, p i ⊗ₜ[ℚ] q i) = rowTensorMatrix p C := by
  obtain ⟨C, hdet, hT⟩ := exists_integral_pair_matrix hp hq hL
  refine ⟨(fun i j => (C i j : ℚ)), ?_, hT⟩
  rw [abs_det_rationalCast, hdet, Nat.cast_one]

/-- The determinant comparison applies inside the common rational span of the two families. -/
theorem relIndex_eq_of_tensor_families {p q : ι → V}
    (hp : LinearIndependent ℚ p) (hq : LinearIndependent ℚ q)
    (hspan : Submodule.span ℚ (Set.range p) = Submodule.span ℚ (Set.range q))
    {A B : Matrix ι ι ℚ} (hA : |A.det| = 1) (hB : |B.det| = 1)
    (hT : rowTensorMatrix p A = rowTensorMatrix q B) :
    (AddSubgroup.closure (Set.range p)).relIndex
        (AddSubgroup.closure (Set.range p) ⊔ AddSubgroup.closure (Set.range q)) =
      (AddSubgroup.closure (Set.range q)).relIndex
        (AddSubgroup.closure (Set.range p) ⊔ AddSubgroup.closure (Set.range q)) := by
  let S := Submodule.span ℚ (Set.range p)
  let bp : Basis ι ℚ S := Basis.span hp
  let bq : Basis ι ℚ S := (Basis.span hq).map (LinearEquiv.ofEq _ _ hspan.symm)
  have hbp (i) : S.subtype (bp i) = p i := Basis.coe_span_apply hp i
  have hbq (i) : S.subtype (bq i) = q i := by simp [bq]
  obtain ⟨f, hf⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hfp (i) : f (p i) = bp i := by
    rw [← hbp i]
    exact LinearMap.congr_fun hf (bp i)
  have hfq (i) : f (q i) = bq i := by
    rw [← hbq i]
    exact LinearMap.congr_fun hf (bq i)
  have ht : rowTensorMatrix bp A = rowTensorMatrix bq B := by
    have h := congrArg (TensorProduct.map f f) hT
    simpa only [rowTensorMatrix, map_sum, LinearMap.map_smul, TensorProduct.map_tmul, hfp, hfq]
      using h
  have h := relIndex_eq_of_unimodular_tensor bp bq hA hB ht
  let P := AddSubgroup.closure (Set.range bp)
  let Q := AddSubgroup.closure (Set.range bq)
  let e := S.subtype.toAddMonoidHom
  have he : Function.Injective e := Subtype.val_injective
  have ep : P.map e = AddSubgroup.closure (Set.range p) := by
    change (AddSubgroup.closure (Set.range bp)).map e = _
    rw [e.map_closure, ← Set.range_comp, show e ∘ bp = p from funext hbp]
  have eq : Q.map e = AddSubgroup.closure (Set.range q) := by
    change (AddSubgroup.closure (Set.range bq)).map e = _
    rw [e.map_closure, ← Set.range_comp, show e ∘ bq = q from funext hbq]
  rw [← ep, ← eq, ← AddSubgroup.map_sup, AddSubgroup.relIndex_map_map_of_injective P _ he,
    AddSubgroup.relIndex_map_map_of_injective Q _ he]
  exact h

end Counting
