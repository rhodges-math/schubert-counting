module

public import SchubertCounting.Paper.CountingResidueChartEquations

/-! # The incidence chart on an arbitrary invertible row minor -/

@[expose] public section

namespace Counting.Incidence

open Matrix MvPolynomial

section Graph

variable {R ι τ : Type*} [CommRing R] [Fintype τ] [DecidableEq τ]

/-- The incidence numerator is the determinant with exactly one row replaced. -/
theorem incidence_rowReplacement_det (A : Matrix ι τ R) (I : τ → ι) (p : ι) (j : τ) :
    (A * (A.submatrix I id).adjugate) p j =
      ((A.submatrix I id).updateRow j (A p)).det := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply, mul_comm]

private theorem incidence_graph_numerator (A : Matrix ι τ R) (I : τ → ι)
    (hI : IsUnit (A.submatrix I id).det) :
    (A.submatrix I id).det • (A * (A.submatrix I id)⁻¹) = A * (A.submatrix I id).adjugate := by
  rw [Matrix.inv_def, Matrix.mul_smul, smul_smul, Ring.mul_inverse_cancel _ hI, one_smul]

/-- On the open set where the selected minor is a unit, the incidence image
is the graph over those coordinates, over any commutative coefficient algebra. -/
theorem incidence_image_iff_graph (A : Matrix ι τ R) (I : τ → ι) (g : ι → R)
    (hI : IsUnit (A.submatrix I id).det) :
    (∃! s, g = A *ᵥ s) ↔ ∀ p ∉ Set.range I,
      g p = ∑ j : τ, (A * (A.submatrix I id)⁻¹) p j * g (I j) := by
  let B := A.submatrix I id
  have hRow (p : ι) :
      B.det * (∑ j : τ, (A * B⁻¹) p j * g (I j)) = ((A * B.adjugate) *ᵥ (g ∘ I)) p := by
    change (B.det • ((A * B⁻¹) *ᵥ (g ∘ I))) p = _
    rw [← smul_mulVec, incidence_graph_numerator A I hI]
  rw [cramerGraph_ring_iff A I g hI]
  exact ⟨fun h p hp => hI.mul_left_cancel ((h p hp).trans (hRow p).symm),
    fun h p hp => (congrArg (B.det * ·) (h p hp)).trans (hRow p)⟩

end Graph

section Field

variable {K ι τ : Type*} [Field K] [Fintype τ] [DecidableEq τ]

/-- Each graph coefficient is a row-replacement determinant divided by the
defining determinant. The replacement stays in its original slot. -/
theorem incidence_graphCoeff_eq_div (A : Matrix ι τ K) (I : τ → ι)
    (hI : (A.submatrix I id).det ≠ 0) (p : ι) (j : τ) :
    (A * (A.submatrix I id)⁻¹) p j =
      ((A.submatrix I id).updateRow j (A p)).det / (A.submatrix I id).det := by
  have hNum := incidence_graph_numerator A I (isUnit_iff_ne_zero.2 hI)
  apply (eq_div_iff hI).2
  rw [mul_comm]
  exact (congrFun (congrFun hNum p) j).trans (incidence_rowReplacement_det A I p j)

end Field

section Degree

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))
variable {K : Type*} [CommRing K]

local notation "d" => numParams a a' z

private theorem formalMatZ_cast :
    (formalMatZ a a' z).map (MvPolynomial.map (Int.castRingHom K)) =
      paramMatrix a a' z (fun i => (X i : MvPolynomial (Fin d) K)) := by
  rw [formalMatZ, paramMatrix_map]
  congr 1
  funext i
  exact MvPolynomial.map_X _ _

/-- The scalar incidence entries are multiaffine over every coefficient ring. -/
theorem degreeOf_incidence_entry (i : Fin d) (p : LowerPos n) (j : AllowedPos z) :
    degreeOf i (paramMatrix a a' z (fun t => (X t : MvPolynomial (Fin d) K)) p j) ≤ 1 := by
  let q := formalMatZ a a' z p j
  have hK := congrFun (congrFun (formalMatZ_cast (K := K) a a' z) p) j
  have hℂ := congrFun (congrFun (formalMatZ_cast (K := ℂ) a a' z) p) j
  change MvPolynomial.map (Int.castRingHom K) q = _ at hK
  change MvPolynomial.map (Int.castRingHom ℂ) q = _ at hℂ
  rw [← hK]
  apply degreeOf_le_iff.mpr
  intro m hm
  have hq := MvPolynomial.support_map_subset (Int.castRingHom K) q hm
  have hC : m ∈ (MvPolynomial.map (Int.castRingHom ℂ) q).support := by
    rw [MvPolynomial.support_map_of_injective q (Int.cast_injective (α := ℂ))]
    exact hq
  rw [hℂ] at hC
  exact degreeOf_le_iff.mp (degreeOf_formalMatrix_le a a' z i p j) m hC

/-- A minor and its single-row replacements have degree at most the source
dimension in each parameter. -/
theorem degreeOf_incidence_rowMinors (I : AllowedPos z → LowerPos n) (i : Fin d)
    (p : LowerPos n) (j : AllowedPos z) :
    let A := paramMatrix a a' z fun t => (X t : MvPolynomial (Fin d) K)
    let B := A.submatrix I id
    degreeOf i B.det ≤ Fintype.card (AllowedPos z) ∧
      degreeOf i (B.updateRow j (A p)).det ≤ Fintype.card (AllowedPos z) := by
  intro A B
  refine ⟨degreeOf_det_le _ i (fun l k => degreeOf_incidence_entry a a' z i (I l) k), ?_⟩
  apply degreeOf_det_le
  intro l k
  by_cases hl : l = j
  · subst l
    rw [Matrix.updateRow_self]
    exact degreeOf_incidence_entry a a' z i p k
  · rw [Matrix.updateRow_ne hl]
    exact degreeOf_incidence_entry a a' z i (I l) k

end Degree

end Counting.Incidence
