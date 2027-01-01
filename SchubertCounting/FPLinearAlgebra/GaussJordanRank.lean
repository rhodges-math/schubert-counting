module

public import SchubertCounting.FPLinearAlgebra.GaussJordanKernel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The rank computed by Gauss–Jordan elimination

The rank of the `m × n` rectangle of `M` (`Matrix.rank` of `FPLinearAlgebra.toMat M m n`) is
the number of pivots of the run, `rowStart (gjRun m n M) m n`
(`FPLinearAlgebra.rank_toMat_eq`). The proof compares kernels: the run has the kernel of its
input, and the kernel of a reduced echelon form has the basis of free-column vectors
(`FPLinearAlgebra.finrank_ker_echelon`); rank and nullity add up to `n`.

## Main definitions

* `FPLinearAlgebra.toMat M m n`: the rectangle as a matrix over `Fin m × Fin n`.

## Main results

* `FPLinearAlgebra.mulVec_eq_zero_iff`: the matrix kernel is the homogeneous system.
* `FPLinearAlgebra.rank_toMat_eq`: **the rank is the number of pivots.**
-/

@[expose] public section

namespace FPLinearAlgebra

open LinearProgramming Finset Module Matrix

variable {K : Type*} [Field K]

/-- The `m × n` rectangle of `M` as a matrix. -/
def toMat (M : ℕ → ℕ → K) (m n : ℕ) : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => M i j

/-- A vector over `Fin n`, extended by zero to all of `ℕ`. -/
def extZero {n : ℕ} (v : Fin n → K) (b : ℕ) : K := if h : b < n then v ⟨b, h⟩ else 0

/-- The homogeneous system only reads the coordinates below `n`. -/
theorem rowsKill_congr {M : ℕ → ℕ → K} {m n : ℕ} {x x' : ℕ → K} (h : ∀ b < n, x b = x' b) :
    RowsKill M m n x ↔ RowsKill M m n x' := by
  have hs : ∀ a, ∑ b ∈ range n, M a b * x b = ∑ b ∈ range n, M a b * x' b := fun a =>
    Finset.sum_congr rfl fun b hb => by rw [h b (Finset.mem_range.mp hb)]
  simp only [RowsKill, hs]

/-- **The matrix kernel is the homogeneous system.** -/
theorem mulVec_eq_zero_iff (M : ℕ → ℕ → K) (m n : ℕ) (v : Fin n → K) :
    toMat M m n *ᵥ v = 0 ↔ RowsKill M m n (extZero v) := by
  have hrow : ∀ a : Fin m, (toMat M m n *ᵥ v) a = ∑ b ∈ range n, M a b * extZero v b := by
    intro a
    simp only [Matrix.mulVec, dotProduct, toMat, Matrix.of_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun b => M a b * extZero v b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [extZero, j.isLt]
  constructor
  · intro h a ha
    rw [← hrow ⟨a, ha⟩, h, Pi.zero_apply]
  · intro h
    funext a
    rw [hrow, Pi.zero_apply, h a a.isLt]

/-- Matrices with the same homogeneous solutions have the same rank. -/
theorem rank_eq_of_rowsKill {M N : ℕ → ℕ → K} {m n : ℕ}
    (h : ∀ x, RowsKill M m n x ↔ RowsKill N m n x) : (toMat M m n).rank = (toMat N m n).rank := by
  have hker : LinearMap.ker (toMat M m n).mulVecLin = LinearMap.ker (toMat N m n).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_eq_zero_iff, h]
  have h1 := LinearMap.finrank_range_add_finrank_ker (toMat M m n).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (toMat N m n).mulVecLin
  simp only [← Matrix.finrank_range_mulVecLin]
  rw [hker] at h1
  omega

variable [DecidableEq K]

omit [DecidableEq K] in
/-- The number of pivots is at most the number of columns. -/
theorem r_le_n {R : ℕ → ℕ → K} {m n r : ℕ} {pc : ℕ → ℕ} (h : EchInv R m n r pc) : r ≤ n := by
  have hsub : (range r).image pc ⊆ range n := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (h.pc_lt k (Finset.mem_range.mp hk))
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn (fun k hk l hl he => pc_inj h (Finset.mem_range.mp hk)
    (Finset.mem_range.mp hl) he), Finset.card_range, Finset.card_range] at this

/-- **The nullity of a reduced echelon form** with `r` pivots is `n - r`. -/
theorem finrank_ker_echelon {R : ℕ → ℕ → K} {m n r : ℕ} {pc : ℕ → ℕ}
    (h : EchInv R m n r pc) : finrank K (LinearMap.ker (toMat R m n).mulVecLin) = n - r := by
  let g : {f // f ∈ freeCols R n r} → (Fin n → K) := fun f j => kerVec R n r f j
  have hfree : ∀ f : {f // f ∈ freeCols R n r}, pivAt R n r f = r := fun f =>
    (Finset.mem_filter.mp f.2).2
  have hind : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hin : (i : ℕ) < n := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
    have := congrFun hc ⟨i, hin⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g] at this
    rw [Finset.sum_eq_single i] at this
    · rwa [kerVec_free (hfree i), ite_eq_left rfl, mul_one] at this
    · intro j _ hji
      rw [kerVec_free (hfree i), ite_eq_right (fun he => hji (Subtype.ext he.symm)), mul_zero]
    · intro hn; exact absurd (Finset.mem_univ i) hn
  have hspan : Submodule.span K (Set.range g) = LinearMap.ker (toMat R m n).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_eq_zero_iff]
      refine (rowsKill_congr fun b hb => ?_).mpr (rowsKill_kerVec h f.2)
      simp [extZero, hb, g]
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_eq_zero_iff] at hv
      have hv' : v = ∑ f : {f // f ∈ freeCols R n r}, extZero v f • g f := by
        funext j
        have := eq_sum_kerVec h hv j j.isLt
        have hj : extZero v j = v j := by simp [extZero]
        rw [hj] at this
        rw [this, Finset.sum_apply, ← Finset.sum_coe_sort (freeCols R n r)]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp [g]
      rw [hv']
      exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  rw [← hspan, finrank_span_eq_card hind, Fintype.card_coe, card_free h]

/-- **The rank is the number of pivots of the Gauss–Jordan run.** -/
theorem rank_toMat_eq (M : ℕ → ℕ → K) (m n : ℕ) :
    (toMat M m n).rank = rowStart (gjRun m n M) m n := by
  obtain ⟨r, pc, h⟩ := echInv_gjRun M m n
  rw [rowStart_eq h, rank_eq_of_rowsKill fun x => (rowsKill_gjRun M m n n x).symm]
  have h1 := LinearMap.finrank_range_add_finrank_ker (toMat (gjRun m n M) m n).mulVecLin
  rw [finrank_ker_echelon h, Module.finrank_fin_fun] at h1
  have := r_le_n h
  simp only [← Matrix.finrank_range_mulVecLin]
  unfold gjRun at h1
  omega

end FPLinearAlgebra
