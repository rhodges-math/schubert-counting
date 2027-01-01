module

public import SchubertCounting.Paper.CountingGaussTransferCyclicOperator
public import SchubertCounting.SkewFields.Systems
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Solving the cyclic anchor system before splitting

The supported incidence is linear over the center. Splitting sends every
source column to its tensor evaluation and is injective. An invertible
split anchor therefore gives an injective, hence surjective, linear
anchor map over the center.
-/

@[expose] public section

namespace Counting.Incidence

open SkewFields Matrix
open scoped Kronecker

variable {K D F c : Type*} [Field K] [DivisionRing D] [Algebra K D] [Field F]
variable [Fintype c] [DecidableEq c]
variable {n : ℕ} {z : Equiv.Perm (Fin n)}

/-- The supported anchor equations as a linear map over central scalars. -/
def supportedAnchorLinear (X Y : Matrix (Fin n) (Fin n) D) (obs : AllowedPos z → LowerPos n) :
    (AllowedPos z → D) →ₗ[K] (AllowedPos z → D) where
  toFun s j := ∑ f : AllowedPos z, X (obs j).row f.1.row * s f * Y f.1.col (obs j).col
  map_add' s t := by
    funext j
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a s := by
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_assoc _ (algebraMap K D a), ← Algebra.commutes a (X (obs j).row f.1.row)]
    simp only [mul_assoc]

/-- The supported source gives the anchor values by ordinary two-sided matrix
multiplication. -/
theorem supportedAnchorLinear_apply (X Y : Matrix (Fin n) (Fin n) D)
    (obs : AllowedPos z → LowerPos n) (s : AllowedPos z → D) (j : AllowedPos z) :
    supportedAnchorLinear (K := K) X Y obs s j =
      (X * supportedMatrix s * Y) (obs j).row (obs j).col :=
  (mul_supportedMatrix_mul_apply X Y s _ _).symm

/-- The scalar tensor matrix on the blocks of the split anchor rows. -/
def splitAnchorMatrix (φ : D →+* Matrix c c F) (X Y : Matrix (Fin n) (Fin n) D)
    (obs : AllowedPos z → LowerPos n) :
    Matrix (AllowedPos z × (c × c)) (AllowedPos z × (c × c)) F :=
  fun p q =>
    (φ (X (obs p.1).row q.1.1.row) ⊗ₖ (φ (Y q.1.1.col (obs p.1).col))ᵀ) p.2 q.2

/-- Stack the row-wise split coordinates of a cyclic source column. -/
def packSplitSource (φ : D →+* Matrix c c F) (s : AllowedPos z → D) :
    AllowedPos z × (c × c) → F :=
  fun p => (φ (s p.1))ᵀ.vec p.2

/-- Packing an injective splitting representation loses no source coordinates. -/
theorem packSplitSource_injective (φ : D →+* Matrix c c F) (hφ : Function.Injective φ) :
    Function.Injective (packSplitSource (z := z) φ) := by
  intro s t he
  funext j
  apply hφ
  apply Matrix.transpose_injective
  apply Matrix.vec_inj.mp
  funext p
  exact congrFun he (j, p)

/-- Splitting commutes with the supported anchor linear map. -/
theorem splitAnchorMatrix_mulVec_pack (φ : D →+* Matrix c c F)
    (X Y : Matrix (Fin n) (Fin n) D) (obs : AllowedPos z → LowerPos n) (s : AllowedPos z → D) :
    splitAnchorMatrix φ X Y obs *ᵥ packSplitSource φ s =
      packSplitSource φ (supportedAnchorLinear (K := K) X Y obs s) := by
  funext j
  have h := congrFun (split_sandwich_rowVec φ X Y s (obs j.1)) j.2
  rw [← supportedAnchorLinear_apply (K := K) X Y obs s] at h
  simpa only [Matrix.mulVec, dotProduct, splitAnchorMatrix, packSplitSource, Fintype.sum_prod_type,
    Finset.sum_apply] using h.symm

/-- Invertibility of the split square gives existence and uniqueness over the
center of the cyclic division algebra. -/
theorem supportedAnchorLinear_bijective_of_split [FiniteDimensional K D]
    (φ : D →+* Matrix c c F) (hφ : Function.Injective φ)
    (X Y : Matrix (Fin n) (Fin n) D) (obs : AllowedPos z → LowerPos n)
    (hJ : IsUnit (splitAnchorMatrix φ X Y obs)) :
    Function.Bijective (supportedAnchorLinear (K := K) X Y obs) := by
  classical
  have hinj : Function.Injective (supportedAnchorLinear (K := K) X Y obs) := by
    intro s t hst
    apply packSplitSource_injective φ hφ
    have h₁ : splitAnchorMatrix φ X Y obs *ᵥ (packSplitSource φ s - packSplitSource φ t) = 0 := by
      rw [Matrix.mulVec_sub, splitAnchorMatrix_mulVec_pack (K := K),
        splitAnchorMatrix_mulVec_pack (K := K), hst, sub_self]
    exact sub_eq_zero.mp ((isUnit_iff_mulVec_eq_zero _).mp hJ _ h₁)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Counting.Incidence
