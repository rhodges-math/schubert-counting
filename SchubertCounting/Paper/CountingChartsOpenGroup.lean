module

public import SchubertCounting.Paper.CountingChartsOpenPoly
public import SchubertCounting.Paper.CountingTangentDiagonal
public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnWeylPoints
public import SchubertCounting.ReductiveGroups.GLn.UpperTriangularIdeal
public import SchubertCounting.ReductiveGroups.Groups.Cells.PointFlagSpace
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupOpposite

/-!
# Points of `GL_n` as matrices (recovery of the chart parameters, `h = 1`)

The dictionary between the rational points of the general linear group of the geometry library
and invertible matrices, used to transfer the irreducibility of the open Richardson cell to the
representatives `R_{a,z}` of the recovery of the chart parameters:

* the Weyl representative of `σ` is `P_σ` times an invertible diagonal matrix
  (`glMat_weylPoint`);
* the Borel points are the upper triangular matrices (`mem_borel_iff`);
* the longest Weyl element reverses the coordinates (`longest_perm_antitone`).
-/

@[expose] public section

namespace Counting

open Matrix ReductiveGroups ReductiveGroups.GLn

variable {K : Type*} [Field K] {n : ℕ}

/-- An upper triangular invertible matrix lies in `B⁺`. -/
theorem inUpperBorel_of_isUnit {A : Matrix (Fin n) (Fin n) K} (hU : IsUpper A) (hA : IsUnit A) :
    InUpperBorel A := by
  refine ⟨hU, fun k => isUnit_iff_ne_zero.2 ?_⟩
  have hdet : A.det = ∏ i, A i i := Matrix.det_of_isUpperTriangular fun i j h => hU i j h
  have h0 : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  rw [hdet] at h0
  exact Finset.prod_ne_zero_iff.1 h0 k (Finset.mem_univ k)

/-- An invertible diagonal matrix lies in `B⁺`. -/
theorem inUpperBorel_diagonal {d : Fin n → K} (hd : ∀ i, d i ≠ 0) : InUpperBorel (diagonal d) :=
  ⟨fun r c h => Matrix.diagonal_apply_ne _ h.ne', fun k => by
    rw [Matrix.diagonal_apply_eq]; exact (hd k).isUnit⟩

variable [IsAlgClosed K]

/-- The matrix of a rational point of `GL_n`. -/
noncomputable def glMat (g : (groupData K n).points) : Matrix (Fin n) (Fin n) K :=
  (groupDataPointsEquiv K n g : Matrix (Fin n) (Fin n) K)

/-- The point of `GL_n` of an invertible matrix. -/
noncomputable def glPoint (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) : (groupData K n).points :=
  (groupDataPointsEquiv K n).symm hA.unit

/-- The matrix of a product of points is the product of the matrices. -/
theorem glMat_mul (g h : (groupData K n).points) : glMat (g * h) = glMat g * glMat h := by
  simp [glMat, map_mul]

/-- The matrix of a point is invertible. -/
theorem isUnit_glMat (g : (groupData K n).points) : IsUnit (glMat g) :=
  (groupDataPointsEquiv K n g).isUnit

/-- **The Borel points are the upper triangular matrices.** -/
theorem mem_borel_iff (g : (groupData K n).points) :
    g ∈ (groupData K n).borelPoints ↔ IsUpper (glMat g) := by
  rw [groupDataPoints_borel]
  exact ⟨fun h r c hc => h hc, fun h i j hij => h i j hij⟩

variable [CharZero K]

/-- **The Weyl representative of `σ`** is `P_σ` times an invertible diagonal matrix. -/
theorem glMat_weylPoint (σ : Equiv.Perm (Fin n)) : ∃ d : Fin n → K, (∀ i, d i ≠ 0) ∧
    glMat ((groupData K n).weylPoint (permutationWeylEquiv K n σ)) = permBlock σ * diagonal d := by
  set N := glMat ((groupData K n).weylPoint (permutationWeylEquiv K n σ))
  have hs : ∀ i a, i ≠ σ a → N i a = 0 := fun i a h => weylPoint_matrix_support K n σ a i h
  refine ⟨fun a => N (σ a) a, fun a ha => ?_, ?_⟩
  · have h0 : N.det = 0 := Matrix.det_eq_zero_of_column_eq_zero a fun i => by
      by_cases h : i = σ a
      · rw [h]; exact ha
      · exact hs i a h
    exact ((Matrix.isUnit_iff_isUnit_det N).1 (isUnit_glMat _)).ne_zero h0
  · ext i a
    rw [Matrix.mul_diagonal, permBlock_apply]
    split_ifs with h
    · rw [h, one_mul]
    · rw [hs i a h, zero_mul]

/-- The permutation of the longest Weyl element. -/
noncomputable def longestPerm : Equiv.Perm (Fin n) :=
  (permutationWeylEquiv K n).symm (groupData K n).longestElement

/-- **The longest Weyl element reverses the coordinates**: it reverses the signs of the roots
`e_i - e_j`. -/
theorem longest_perm_antitone {i j : Fin n} (hij : i < j) :
    longestPerm (K := K) j < longestPerm (K := K) i := by
  set τ := longestPerm (K := K) (n := n)
  have hw : (groupData K n).longestElement = permutationWeylEquiv K n τ :=
    (MulEquiv.apply_symm_apply _ _).symm
  have hpos := (matrixRootEquiv_positive K n ⟨(i, j), hij.ne⟩).2 hij
  have h2 : ¬ (groupData K n).rootBase.IsPos ((groupData K n).rootSystem.weylGroupToPerm
      (groupData K n).longestElement (matrixRootEquiv K n ⟨(i, j), hij.ne⟩)) :=
    fun h => ((groupData K n).longestElement_isPos_iff _ |>.1 h) hpos
  rw [hw, permutationWeylEquiv_action, matrixRootEquiv_apply, coordinateRootAction_matrixRoot]
    at h2
  have hne : τ i ≠ τ j := fun e => hij.ne (τ.injective e)
  have h3 := matrixRootEquiv_positive K n ⟨(τ i, τ j), hne⟩
  rw [matrixRootEquiv_apply] at h3
  exact lt_of_le_of_ne (not_lt.1 fun h => h2 (h3.2 h)) hne.symm

end Counting
