module

public import SchubertCounting.Paper.CountingOpTransferIncidence
public import SchubertCounting.Paper.CountingSpecAnchorGauss

/-! # `Ψ^(h)_𝒜` under field homomorphisms

A homomorphism of fields `f : F → F'` commutes with `𝓜`, `𝓜_𝒜`, the free blocks and
`Ψ^(h)_𝒜`, and preserves the invertibility of `𝓜_𝒜`.

* `opOutput_map`, `opFree_map`, `opPsi_map`: naturality.
* `isUnit_opAnchor_map_iff`: `𝓜_𝒜` is invertible over `F` exactly when its image over `F'` is.
-/

@[expose] public section

namespace Counting.OpTransfer

open Matrix Incidence Spec

variable {n h : ℕ} {F F' : Type*} [Field F] [Field F'] (f : F →+* F')
variable (a a' z : Equiv.Perm (Fin n)) {d : ℕ}
variable (L : Label n d) (q : Fin d → F) (X : Fin (paramCount a z) → Matrix (Fin h) (Fin h) F)
  (Y : Fin (paramCount a' z) → Matrix (Fin h) (Fin h) F)
  (T : AllowedPos z → Matrix (Fin h) (Fin h) F)

/-- Supported matrices commute with an entrywise ring homomorphism. -/
theorem supportedMatrix_map (s : AllowedPos z → Matrix (Fin h) (Fin h) F) :
    (supportedMatrix s).map f.mapMatrix = supportedMatrix fun g => (s g).map f := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, supportedMatrix, supportedMatrix, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs
  · exact RingHom.mapMatrix_apply f (s g)
  · exact map_zero _

/-- The operator output commutes with a ring homomorphism. -/
theorem opOutput_map (s : AllowedPos z → Matrix (Fin h) (Fin h) F) :
    (opOutput a a' z q X Y s).map f.mapMatrix =
      opOutput a a' z (f ∘ q) (fun i => (X i).map f) (fun i => (Y i).map f)
        (fun g => (s g).map f) := by
  rw [opOutput, opOutput, Matrix.map_mul, Matrix.map_mul, opLeft_map, opRightInv_map,
    supportedMatrix_map]

/-- The free values commute with a ring homomorphism. -/
theorem opFree_map :
    (fun g => (opFree a a' z L q X Y T g).map f) =
      opFree a a' z L (f ∘ q) (fun i => (X i).map f) (fun i => (Y i).map f)
        (fun g => (T g).map f) := by
  funext g
  ext i j
  simp only [opFree, Matrix.map_apply, ← opAnchor_map, ← map_inv_field f]
  rw [Matrix.mulVec, dotProduct, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul]
  rfl

/-- `Ψ` commutes with a ring homomorphism. -/
theorem opPsi_map (p : LowerPos n) :
    (opPsi a a' z L q X Y T p).map f =
      opPsi a a' z L (f ∘ q) (fun i => (X i).map f) (fun i => (Y i).map f)
        (fun g => (T g).map f) p := by
  rw [opPsi, opPsi, ← opFree_map, ← opOutput_map]
  rfl

/-- `𝓜_𝒜` is invertible if and only if its image under a field homomorphism is. -/
theorem isUnit_opAnchor_map_iff :
    IsUnit (opAnchor a a' z L (f ∘ q) (fun i => (X i).map f) (fun i => (Y i).map f)) ↔
      IsUnit (opAnchor a a' z L q X Y) := by
  rw [← opAnchor_map, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
  have hd : ((opAnchor a a' z L q X Y).map f).det = f (opAnchor a a' z L q X Y).det :=
    (f.map_det _).symm
  rw [hd, isUnit_iff_ne_zero, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective]

end Counting.OpTransfer
