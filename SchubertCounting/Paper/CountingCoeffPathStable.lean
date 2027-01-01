module

public import SchubertCounting.Paper.CountingCoeffPathReach

/-!
# Persistence of the reachable subspaces

At a full substitution the pencil sends the copied reachable source isomorphically onto the
copied reachable target. A pair of equal-dimensional subspaces with this invariance traps the
paths at every full point.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E K F ι : Type*} [DivisionRing E] [Field K] [Algebra K E]
  [Fintype F] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- A matrix unit acts invertibly on right columns. -/
private def unitMulVec {σ : Type*} [Fintype σ] [DecidableEq σ] (A : (Matrix σ σ E)ˣ) :
    (σ → E) ≃ₗ[Eᵐᵒᵖ] (σ → E) where
  toLinearMap := mulVecRight (A : Matrix σ σ E)
  invFun := mulVecRight (↑A⁻¹ : Matrix σ σ E)
  left_inv x := by
    change (↑A⁻¹ : Matrix σ σ E) *ᵥ ((↑A : Matrix σ σ E) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv x := by
    change (↑A : Matrix σ σ E) *ᵥ ((↑A⁻¹ : Matrix σ σ E) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

private theorem finrank_map_mulVecUnit {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : (Matrix σ σ E)ˣ) (W : Submodule Eᵐᵒᵖ (σ → E)) :
    finrank Eᵐᵒᵖ (W.map (mulVecRight (A : Matrix σ σ E))) = finrank Eᵐᵒᵖ W :=
  (unitMulVec A).finrank_map_eq W

/-- A pencil carries the copies of a source into the copies of any target containing every
coefficient image. -/
theorem map_sliceSum_tensMat_le (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    {U V : Submodule Eᵐᵒᵖ (Fin n → E)} (h : imgSum C U ≤ V) :
    (sliceSum ι U).map (mulVecRight (tensMat C H)) ≤ sliceSum ι V :=
  (map_le_dirSum C H (sliceSum ι U)).trans
    ((dirSum_sliceSum_le C U).trans fun _ hx a => h (hx a))

omit [Fintype F] in
/-- The full block action on copied subspaces implies the same containment for each copy block. -/
theorem copyBlock_map_le_of_sliceSum (A : Matrix (Fin n × ι) (Fin n × ι) E)
    {U V : Submodule Eᵐᵒᵖ (Fin n → E)}
    (h : (sliceSum ι U).map (mulVecRight A) ≤ sliceSum ι V) (a b : ι) :
    U.map (mulVecRight (copyBlock A a b)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have hs (d : ι) : rkSlice (rkPlace b x) d = if d = b then x else 0 := by
    funext i
    by_cases hd : d = b <;> simp [rkPlace, rkSlice, hd]
  have hp : rkPlace b x ∈ sliceSum ι U := by
    intro d
    rw [hs]
    split_ifs
    · exact hx
    · exact U.zero_mem
  have hy := h ⟨_, hp, rfl⟩ a
  rw [mulVecRight_apply, rkSlice_mulVec] at hy
  have hsum : (∑ t, copyBlock A a t *ᵥ rkSlice (rkPlace b x) t) =
      copyBlock A a b *ᵥ x := by
    rw [Finset.sum_eq_single b]
    · rw [hs, ite_eq_left rfl]
    · intro t _ ht
      rw [hs, ite_eq_right ht, Matrix.mulVec_zero]
    · simp
  rwa [hsum] at hy

/-- At a full point the copied reachable source maps onto the copied reachable target. -/
theorem pathTarget_eq_image (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (v : Fin n → E) (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ)
    (hA : (A : Matrix _ _ E) = tensMat C H) :
    (sliceSum ι (pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v)).map
      (mulVecRight (tensMat C H)) =
      sliceSum ι (pathTarget C v (pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v)) := by
  let W := pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v
  let V := pathTarget C v W
  refine le_antisymm (map_sliceSum_tensMat_le C H (show imgSum C W ≤ V from le_sup_right)) ?_
  intro x hx
  refine ⟨(↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) *ᵥ x, ?_, ?_⟩
  · exact map_sliceSum_of_copyBlock (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E)
      (map_pathTarget_le C _ v) ⟨x, hx, rfl⟩
  · rw [mulVecRight_apply, ← hA, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- The reachable source and target have the same dimension at a nonempty full point. -/
theorem finrank_pathTarget (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (v : Fin n → E) (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ)
    (hA : (A : Matrix _ _ E) = tensMat C H) (hh : 0 < Fintype.card ι) :
    finrank Eᵐᵒᵖ (pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v) =
      finrank Eᵐᵒᵖ
        (pathTarget C v (pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v)) := by
  let W := pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v
  have hM : (sliceSum ι W).map (mulVecRight (tensMat C H)) = sliceSum ι (pathTarget C v W) :=
    pathTarget_eq_image C H v A hA
  have h := finrank_map_mulVecUnit A (sliceSum ι W)
  rw [hA, hM, finrank_sliceSum, finrank_sliceSum] at h
  exact Nat.mul_left_cancel hh h.symm

/-- At any full point, the path columns lie in an invariant source of the same dimension as
its target containing the input. -/
theorem pathColumns_le_of_invariant (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (v : Fin n → E) (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ)
    (hA : (A : Matrix _ _ E) = tensMat C H) {U V : Submodule Eᵐᵒᵖ (Fin n → E)}
    (hv : v ∈ V) (hCV : imgSum C U ≤ V) (hUV : finrank Eᵐᵒᵖ U = finrank Eᵐᵒᵖ V) :
    pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v ≤ U := by
  have hMap : (sliceSum ι U).map (mulVecRight (tensMat C H)) = sliceSum ι V := by
    refine Submodule.eq_of_le_of_finrank_eq (map_sliceSum_tensMat_le C H hCV) ?_
    rw [← hA]
    rw [finrank_map_mulVecUnit, finrank_sliceSum, finrank_sliceSum, hUV]
  have hInv :
      (sliceSum ι V).map (mulVecRight (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E)) ≤
        sliceSum ι U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hMap] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rwa [mulVecRight_apply, mulVecRight_apply, ← hA, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec]
  have hBlock := copyBlock_map_le_of_sliceSum _ hInv
  refine pathColumns_le C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v
    (fun a b => hBlock a b ⟨v, hv, rfl⟩) ?_
  intro a b f
  rintro _ ⟨x, hx, rfl⟩
  rw [mulVecRight_apply, ← Matrix.mulVec_mulVec]
  exact hBlock a b ⟨_, hCV (mulVec_mem_imgSum C f hx), rfl⟩

/-- The reachable span is independent of the nonempty full point used to compute it. -/
theorem pathColumns_eq_of_full {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : F → Matrix (Fin n) (Fin n) E) (H : F → Matrix ι ι K)
    (H' : F → Matrix κ κ K) (v : Fin n → E)
    (A : (Matrix (Fin n × ι) (Fin n × ι) E)ˣ) (hA : (A : Matrix _ _ E) = tensMat C H)
    (A' : (Matrix (Fin n × κ) (Fin n × κ) E)ˣ) (hA' : (A' : Matrix _ _ E) = tensMat C H')
    (hι : 0 < Fintype.card ι) (hκ : 0 < Fintype.card κ) :
    pathColumns C (↑A⁻¹ : Matrix (Fin n × ι) (Fin n × ι) E) v =
      pathColumns C (↑A'⁻¹ : Matrix (Fin n × κ) (Fin n × κ) E) v := by
  refine le_antisymm ?_ ?_
  · exact pathColumns_le_of_invariant C H v A hA (mem_pathTarget C v _)
      le_sup_right (finrank_pathTarget C H' v A' hA' hκ)
  · exact pathColumns_le_of_invariant C H' v A' hA' (mem_pathTarget C v _)
      le_sup_right (finrank_pathTarget C H v A hA hι)

end Counting
