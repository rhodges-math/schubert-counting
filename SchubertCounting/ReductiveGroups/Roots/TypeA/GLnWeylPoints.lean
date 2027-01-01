module

public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnWeyl
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRoots
public import SchubertCounting.ReductiveGroups.GLn.PermutationPoints
public import SchubertCounting.ReductiveGroups.ForMathlib.MatrixRootConjugation

/-!
# Matrices of general-linear Weyl representatives

Weyl representatives transport root weight spaces. The matrix-unit conjugation
formula therefore determines their column supports, with no choice of pinning scalars.
-/

@[expose] public section

namespace ReductiveGroups.GLn

noncomputable section

open TauCeti.GeneralLinear

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)

/-- The Weyl representative conjugates a matrix-unit tangent to its permuted line. -/
theorem weylPoint_root_conjugate (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    ∃ c : K,
      (groupDataPointsEquiv K n ((groupData K n).weylPoint (permutationWeylEquiv K n σ)) :
        Matrix (Fin n) (Fin n) K) * Matrix.single a b 1 *
      (↑((groupDataPointsEquiv K n
        ((groupData K n).weylPoint (permutationWeylEquiv K n σ)))⁻¹) :
          Matrix (Fin n) (Fin n) K) = c • Matrix.single (σ a) (σ b) 1 := by
  let G := groupData K n
  let w := permutationWeylEquiv K n σ
  let g := G.weylPoint w
  let e := Derivation.cotangentLinearEquiv
    (R := K) (A := coordinateHopfAlgebra K n) (B := K)
  let d : G.tangent := e (matrixUnitTangent a b)
  have hd : d ∈ G.rootWeightSpace (matrixRoot n a b hab) :=
    matrix_unit_mem_root_weight (K := K) n a b hab
  have hmap : ReductiveGroups.affineGroupAdjointLieEquiv g d ∈
      G.rootWeightSpace (matrixRoot n (σ a) (σ b) (fun h => hab (σ.injective h))) := by
    have hmem : ReductiveGroups.affineGroupAdjointLieEquiv g d ∈
        (G.rootWeightSpace (matrixRoot n a b hab)).map
          (ReductiveGroups.affineGroupAdjointLieEquiv g).toLinearEquiv.toLinearMap :=
      Submodule.mem_map.mpr ⟨d, hd, rfl⟩
    rw [G.weylPoint_rootWeightSpace] at hmem
    simpa only [G, w, permutationWeylEquiv_action, coordinateRootAction_matrixRoot] using hmem
  obtain ⟨c, hc⟩ := matrix_root_tangent (K := K) n (σ a) (σ b)
    (fun h => hab (σ.injective h)) (ReductiveGroups.affineGroupAdjointLieEquiv g d) hmap
  have hm : tangentMatrix n d = Matrix.single a b 1 :=
    (cotangentDualMatrixEquiv_apply (matrixUnitTangent a b)).symm.trans
      (cotangentDualMatrixEquiv_matrixUnitTangent a b)
  refine ⟨c, ?_⟩
  calc
    _ = (groupDataPointsEquiv K n g : Matrix (Fin n) (Fin n) K) * tangentMatrix n d *
        (↑((groupDataPointsEquiv K n g)⁻¹) : Matrix (Fin n) (Fin n) K) :=
      congrArg (fun M : Matrix (Fin n) (Fin n) K =>
        (groupDataPointsEquiv K n g : Matrix (Fin n) (Fin n) K) * M *
          (↑((groupDataPointsEquiv K n g)⁻¹) : Matrix (Fin n) (Fin n) K)) hm.symm
    _ = tangentMatrix n (ReductiveGroups.affineGroupAdjointLieEquiv g d) :=
      (tangentMatrix_adjoint (K := K) n g d).symm
    _ = _ := hc

/-- Column `a` of a Weyl representative is supported at the permuted row `σ a`. -/
theorem weylPoint_matrix_support (σ : Equiv.Perm (Fin n)) (a i : Fin n) (hi : i ≠ σ a) :
    (groupDataPointsEquiv K n ((groupData K n).weylPoint (permutationWeylEquiv K n σ)) :
      Matrix (Fin n) (Fin n) K) i a = 0 :=
  Matrix.column_support_of_root_conj _ σ (weylPoint_root_conjugate K n σ) a i hi

/-- A Weyl representative and its coordinate permutation matrix differ on the right by
a Borel point. -/
theorem permutation_inv_weyl_mem_borel (σ : Equiv.Perm (Fin n)) :
    permutationPoint K n σ⁻¹ * (groupData K n).weylPoint (permutationWeylEquiv K n σ) ∈
      (groupData K n).borelPoints := by
  rw [groupDataPoints_borel]
  simp only [map_mul, Matrix.GeneralLinearGroup.coe_mul, permutationPoint_matrix,
    Matrix.permMatrixHom_apply, inv_inv]
  change (σ.toPEquiv.toMatrix *
    (groupDataPointsEquiv K n ((groupData K n).weylPoint (permutationWeylEquiv K n σ)) :
      Matrix (Fin n) (Fin n) K)).IsUpperTriangular
  rw [PEquiv.toMatrix_toPEquiv_mul]
  intro i j hji
  change (groupDataPointsEquiv K n
    ((groupData K n).weylPoint (permutationWeylEquiv K n σ)) :
      Matrix (Fin n) (Fin n) K) (σ i) j = 0
  apply weylPoint_matrix_support K n σ j (σ i)
  exact σ.injective.ne (ne_of_gt hji)

end

end ReductiveGroups.GLn
