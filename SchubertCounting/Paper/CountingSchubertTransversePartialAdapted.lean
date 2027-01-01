module

public import SchubertCounting.FlagVarieties.Charts.BigCellPoints
public import SchubertCounting.Paper.CountingShears

/-! # Complete refinements in partial flag pivot charts -/

@[expose] public section

namespace Counting

open FlagVarieties FlagVarieties.Foundations
open scoped Matrix

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A split partial flag in a common pivot chart extends to a complete flag in
that chart. Each column is projected onto the first retained subspace whose rank
exceeds the column index. This construction works over the dual numbers. -/
theorem exists_partial_adapted_flag_frame (v : Equiv.Perm (Fin n)) (cuts : Finset ℕ)
    (hn : n ∈ cuts) (P : ℕ → Submodule R (Fin n → R))
    (hm : Monotone P) (hp : ∀ j ∈ cuts, IsCompl (P j) (tailSpan v j)) :
    ∃ (U : Matrix (Fin n) (Fin n) R) (hU : IsLowerUnitriangular U),
      ∀ j : Fin (n + 1), j.val ∈ cuts →
        ((matrixFlag ((v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) * U)
          (isUnit_det_perm_mul v hU)).step j).toSubmodule = P j.val := by
  classical
  have hnext (k : Fin n) : ∃ j, j ∈ cuts ∧ k.val < j := ⟨n, hn, k.isLt⟩
  let next (k : Fin n) : ℕ := Nat.find (hnext k)
  have hcut (k) : next k ∈ cuts := (Nat.find_spec (hnext k)).1
  have hlt (k) : k.val < next k := (Nat.find_spec (hnext k)).2
  have hle (k : Fin n) (j : ℕ) (hj : j ∈ cuts) (hkj : k.val < j) : next k ≤ j :=
    Nat.find_min' (hnext k) ⟨hj, hkj⟩
  let col (k : Fin n) : Fin n → R := (P (next k)).projection (tailSpan v (next k))
    (hp (next k) (hcut k)) (Pi.single (v k) 1)
  have hmcol (k) : col k ∈ P (next k) := Submodule.projection_apply_mem _ _
  have hdiff (k) : Pi.single (v k) 1 - col k ∈ tailSpan v (next k) :=
    Submodule.sub_projection_mem _ _
  have hcol (i k : Fin n) (hi : i.val < next k) :
      col k (v i) = (Pi.single (v k) (1 : R) : Fin n → R) (v i) := by
    have he := mem_tailSpan_iff.mp (hdiff k) i hi
    exact (sub_eq_zero.mp he).symm
  let U : Matrix (Fin n) (Fin n) R := fun i k => col k (v i)
  have hu : IsLowerUnitriangular U := by
    refine ⟨?_, ?_⟩
    · intro i k hik
      have h : i < k := OrderDual.toDual_lt_toDual.mp hik
      change col k (v i) = 0
      rw [hcol i k ((Fin.lt_def.mp h).trans (hlt k)), Pi.single_eq_of_ne (v.injective.ne h.ne)]
    · intro i
      change col i (v i) = 1
      rw [hcol i i (hlt i), Pi.single_eq_same]
  let G := (v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) * U
  have hG : IsUnit G.det := isUnit_det_perm_mul v hu
  let F := matrixFlag G hG
  have hF : InBigCell v F := inBigCell_matrixFlag_perm_mul v hu
  refine ⟨U, hu, fun j hj => ?_⟩
  let W := (F.step j).toSubmodule
  let B : Submodule R (Fin n → R) := tailSpan v j.val
  have hW : IsCompl W B := hF j
  have hWV : W ≤ P j.val := by
    change ((matrixFlag G hG).step j).toSubmodule ≤ P j.val
    rw [matrixFlag_step, stdSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have he : Matrix.toLin' G ((Pi.basisFun R (Fin n)) k) = col k := by
      ext r
      rw [Pi.basisFun_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      change ((permBlock v : Matrix (Fin n) (Fin n) R) * U) r k = _
      rw [permBlock_mul_apply]
      change col k (v (v.symm r)) = col k r
      rw [Equiv.apply_symm_apply]
    rw [he]
    exact hm (hle k j.val hj hk) (hmcol k)
  change W = P j.val
  apply le_antisymm hWV
  intro x hx
  let y : Fin n → R := W.projection B hW x
  have hy : y ∈ W := Submodule.projection_apply_mem _ _
  have ht : x - y ∈ B := Submodule.sub_projection_mem _ _
  have hp' : x - y ∈ P j.val := (P j.val).sub_mem hx (hWV hy)
  have hz := (Submodule.disjoint_def.mp (hp j.val hj).disjoint) _ hp' ht
  exact (sub_eq_zero.mp hz).symm ▸ hy

end Counting
