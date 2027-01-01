module

public import SchubertCounting.Paper.CountingCoeffPathTuple
public import SchubertCounting.Paper.CountingCoeffPathBases
public import SchubertCounting.Paper.CountingCoeffPathTensorBorder
public import SchubertCounting.Paper.CountingLetterRankTensorLaurent

/-!
# Path tuples as central affine substitutions

The constant letter of a path tuple is invertible. Reindexing the copy space as a finite
ordinal relates the path formula to the central tensor rank theorem.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {K E α ι : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {s h : ℕ}

/-- Constants of a central field also act centrally on Laurent series. -/
noncomputable scoped instance coeffLaurAlgebra : Algebra K (Laur E) :=
  ((MNSeries.C : E →+* Laur E).comp (algebraMap K E)).toAlgebra' fun c x =>
    laur_ext fun j => by
      change coeffL (MNSeries.C (algebraMap K E c) * x) j =
        coeffL (x * MNSeries.C (algebraMap K E c)) j
      rw [coeffL_C_mul, coeffL_mul_C]
      exact Algebra.commutes c (coeffL x j)

omit [Fintype ι] in
/-- A path tuple based at an affine point has an invertible constant letter. -/
theorem pathTuple_none_isUnit (H : Option ι → Matrix α α K) (hH : H none = 1)
    (es : List (Option ι × α × α)) : IsUnit (pathTuple H es none) := by
  let d := es.length + 1
  let D : ℕ → Matrix α α K := fun k =>
    Matrix.of fun a b => if es[k]? = some (none, a, b) then 1 else 0
  let e := Equiv.prodComm (Fin d) α
  let B := flatMat (bidiagMatrix d (1 : Matrix α α K) D)
  have hB : (pathTuple H es none).submatrix e e = B := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
    change pathTuple H es none (a, i) (b, j) = (bidiagMatrix d (1 : Matrix α α K) D i j) a b
    by_cases h : i = j
    · subst j
      simp [pathTuple, hH, bidiagMatrix, bidiagEdges]
    · by_cases hj : j.val = i.val + 1 <;>
        simp [pathTuple, bidiagMatrix, bidiagEdges, D, h, hj, neg_ite]
  let Bi := flatMat (bidiagInverse d (1 : (Matrix α α K)ˣ) D)
  obtain ⟨h₁, h₂⟩ := bidiagInverse_mul d (1 : (Matrix α α K)ˣ) D
  simp only [Units.val_one] at h₁ h₂
  have hlu : B * Bi = 1 := by
    dsimp only [B, Bi]
    rw [← flatMatBlk_mul, h₂, flatMatBlk_one]
  have hru : Bi * B = 1 := by
    dsimp only [B, Bi]
    rw [← flatMatBlk_mul, h₁, flatMatBlk_one]
  have hu : IsUnit B := ⟨⟨B, Bi, hlu, hru⟩, rfl⟩
  have he : IsUnit ((Matrix.reindexRingEquiv K e) B) := hu.map (Matrix.reindexRingEquiv K e)
  rw [← hB] at he
  simpa [Matrix.reindexRingEquiv, Matrix.reindex, Matrix.submatrix_submatrix] using he

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
/-- Central evaluation after reindexing the copies is the reindexed typed tensor. -/
theorem divisionPencilTensor_eq_tensMat_reindex (C : Option ι → Matrix (Fin s) (Fin s) E)
    (H : Option ι → Matrix α α K) (e : Fin h ≃ α) :
    divisionPencilTensor (RingHom.id E) C (fun f => ((H f).submatrix e e).map (algebraMap K E)) =
      (tensMat C H).submatrix (Equiv.prodCongr (.refl _) e) (Equiv.prodCongr (.refl _) e) :=
  rfl

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
/-- The same reindexing relates the tensors with Laurent coefficients. -/
theorem letterTensorLaur_eq_tensMat_reindex (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (H : Option ι → Matrix α α K) (e : Fin h ≃ α) :
    letterTensorLaur (RingHom.id E) C (fun f => ((H f).submatrix e e).map (algebraMap K E)) =
      (tensMat C H).submatrix (Equiv.prodCongr (.refl _) e) (Equiv.prodCongr (.refl _) e) := by
  have hid (x : Laur E) : mapL (RingHom.id E) x = x :=
    laur_ext fun j => coeffL_mapL (φ := RingHom.id E) x j
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  simp only [letterTensorLaur, divisionPencilTensor, Matrix.map_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_apply, tensMat, hid]
  rfl

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
/-- The endpoint maps of a scalar tensor output select the corresponding copy block. -/
theorem tensor_scalar_apply (u v : Fin s → E) (A : Matrix (Fin s × α) (Fin s × α) E)
    (e : Fin h ≃ α) (a b : Fin h) :
    (rankKronR (h := h) (replicateRow Unit u) *
        A.submatrix (Equiv.prodCongr (.refl _) e) (Equiv.prodCongr (.refl _) e) *
        rankKronR (h := h) (replicateCol Unit v)) ((), a) ((), b) =
      (u ᵥ* copyBlock A (e a) (e b)) ⬝ᵥ v := by
  simp [rankKronR, replicateRow, replicateCol, Matrix.mul_apply, Fintype.sum_prod_type, copyBlock,
    dotProduct, Matrix.vecMul, ite_mul, mul_ite]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
/-- Tensoring an endpoint by the identity repeats it along the copy diagonal. -/
theorem tensorBorderBlock_id_one {m n : Type*} (A : Matrix m n E) :
    tensorBorderBlock (RingHom.id E) A (1 : Matrix (Fin h) (Fin h) E) = rankKronR A := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  by_cases hab : a = b <;> simp [tensorBorderBlock, rankKronR, Matrix.one_apply, hab]

end Counting
