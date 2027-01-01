module

public import Mathlib.LinearAlgebra.Trace
public import SchubertCounting.SchubertIntersections.AdaptedFlags
public import SchubertCounting.Paper.CountingConormalNilpotence
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # The trace pairing of stabilizers and lowering endomorphisms -/

@[expose] public section

namespace Counting

open Schubert.Geometry

variable {K : Type*} [Field K] {n : ℕ}
local notation "V" => CoordinateSpace K n
local notation "End" => Module.End K V

/-- The Lie algebra of the flag stabilizer consists of the endomorphisms preserving its steps. -/
def flagStabilizer (F : CompleteFlag K n) : Submodule K End where
  carrier := {A | ∀ j : Fin (n + 1), (F.step j).map A ≤ F.step j}
  zero_mem' := by
    intro j
    simp
  add_mem' := by
    intro A B hA hB j
    rintro _ ⟨x, hx, rfl⟩
    exact (F.step j).add_mem (hA j ⟨x, hx, rfl⟩) (hB j ⟨x, hx, rfl⟩)
  smul_mem' := by
    intro c A hA j
    rintro _ ⟨x, hx, rfl⟩
    exact (F.step j).smul_mem c (hA j ⟨x, hx, rfl⟩)

private theorem flagStabilizer_entries {F : CompleteFlag K n}
    (b : Module.Basis (Fin n) K V) (hb : ∀ j, b.flag j = F.step j) (A : End) :
    A ∈ flagStabilizer F ↔ ∀ i j : Fin n, j < i → LinearMap.toMatrix b b A i j = 0 := by
  constructor
  · intro h i j hij
    have hx := h j.succ ⟨b j, by rw [← hb]; exact b.self_mem_flag Fin.castSucc_lt_succ, rfl⟩
    rw [← hb] at hx
    rw [LinearMap.toMatrix_apply]
    exact (Module.Basis.mem_flag_iff_repr_eq_zero (b := b)).mp hx i
        (show j.val + 1 ≤ i.val from hij)
  · intro h k
    simp only [LinearMap.toMatrix_apply] at h
    have hle : b.flag k ≤ (b.flag k).comap A :=
        (Module.Basis.flag_le_iff (b := b)).mpr fun j hj => by
      change A (b j) ∈ b.flag k
      refine (Module.Basis.mem_flag_iff_repr_eq_zero (b := b)).mpr fun i hi => ?_
      exact h i j (Fin.castSucc_lt_castSucc_iff.mp (hj.trans_le hi))
    simpa only [hb] using Submodule.map_le_iff_le_comap.mpr hle

private theorem lowersFlag_entries {F : CompleteFlag K n}
    (b : Module.Basis (Fin n) K V) (hb : ∀ j, b.flag j = F.step j) (A : End) :
    LowersFlag A F ↔ ∀ i j : Fin n, j ≤ i → LinearMap.toMatrix b b A i j = 0 := by
  constructor
  · intro h i j hij
    have hx := h j ⟨b j, by rw [← hb]; exact b.self_mem_flag Fin.castSucc_lt_succ, rfl⟩
    rw [← hb] at hx
    rw [LinearMap.toMatrix_apply]
    exact (Module.Basis.mem_flag_iff_repr_eq_zero (b := b)).mp hx i hij
  · intro h k
    simp only [LinearMap.toMatrix_apply] at h
    have hle : b.flag k.succ ≤ (b.flag k.castSucc).comap A :=
      (Module.Basis.flag_le_iff (b := b)).mpr fun j hj => by
        change A (b j) ∈ b.flag k.castSucc
        refine (Module.Basis.mem_flag_iff_repr_eq_zero (b := b)).mpr fun i hi => ?_
        have hj' : j.val < k.val + 1 := hj
        have hi' : k.val ≤ i.val := hi
        exact h i j (show j.val ≤ i.val by omega)
    simpa only [hb] using Submodule.map_le_iff_le_comap.mpr hle

/-- In an adapted basis, a flag-preserving endomorphism is upper triangular. -/
theorem flagStabilizer_basis_iff {F : CompleteFlag K n}
    (b : Module.Basis (Fin n) K V) (hb : ∀ j, b.flag j = F.step j) (A : End) :
    A ∈ flagStabilizer F ↔ ∀ i j : Fin n, j < i → LinearMap.toMatrix b b A i j = 0 :=
  flagStabilizer_entries b hb A

/-- In an adapted basis, lowering a complete flag means being strictly upper triangular. -/
theorem lowersFlag_basis_iff {F : CompleteFlag K n}
    (b : Module.Basis (Fin n) K V) (hb : ∀ j, b.flag j = F.step j) (A : End) :
    LowersFlag A F ↔ ∀ i j : Fin n, j ≤ i → LinearMap.toMatrix b b A i j = 0 :=
  lowersFlag_entries b hb A

private theorem trace_mul_upper {C A : Matrix (Fin n) (Fin n) K}
    (hC : ∀ i j : Fin n, j ≤ i → C i j = 0) (hA : ∀ i j : Fin n, j < i → A i j = 0) :
    (C * A).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ≤ i
  · rw [hC i j hj, zero_mul]
  · rw [hA j i (lt_of_not_ge hj), mul_zero]

/-- The trace annihilator of a flag stabilizer is its space of lowering endomorphisms. -/
theorem lowersFlag_iff_trace_annihilator (C : End) (F : CompleteFlag K n) :
    LowersFlag C F ↔ ∀ A ∈ flagStabilizer F, LinearMap.trace K V (C * A) = 0 := by
  classical
  obtain ⟨b, hb⟩ := SchubertIntersections.exists_basis_flag F
  rw [lowersFlag_entries b hb]
  constructor
  · intro hC A hA
    rw [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_mul]
    exact trace_mul_upper hC ((flagStabilizer_entries b hb A).mp hA)
  · intro h i j hij
    let E : Matrix (Fin n) (Fin n) K := Matrix.single j i 1
    let A : End := (LinearMap.toMatrix b b).symm E
    have hE : LinearMap.toMatrix b b A = E := (LinearMap.toMatrix b b).apply_symm_apply E
    have hA : A ∈ flagStabilizer F := (flagStabilizer_entries b hb A).mpr fun r s hrs => by
      rw [hE]
      by_cases hr : r = j
      · subst r
        have hs : s ≠ i := fun he => (not_lt_of_ge hij) (he ▸ hrs)
        simp [E, Matrix.single, Ne.symm hs]
      · simp [E, Matrix.single, Ne.symm hr]
    have htrace := h A hA
    simpa [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_mul, hE, E,
      Matrix.trace_mul_single]
      using htrace

/-- The sum of trace covectors vanishes on motions having a common flag representative. -/
theorem trace_sum_of_common_motion {ι : Type*} [Fintype ι] (F : CompleteFlag K n)
    (C A : ι → End) (T : End) (hC : ∀ a, LowersFlag (C a) F)
    (hA : ∀ a, A a - T ∈ flagStabilizer F) (hsum : ∑ a, C a = 0) :
    ∑ a, LinearMap.trace K V (C a * A a) = 0 := by
  have h a : LinearMap.trace K V (C a * A a) = LinearMap.trace K V (C a * T) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub]
    exact (lowersFlag_iff_trace_annihilator (C a) F).mp (hC a) _ (hA a)
  simp_rw [h]
  rw [← map_sum, ← Finset.sum_mul, hsum, zero_mul, map_zero]

end Counting
