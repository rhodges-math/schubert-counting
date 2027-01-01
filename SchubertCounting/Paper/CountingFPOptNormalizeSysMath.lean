module

public import SchubertCounting.Paper.CountingFPOptColumnBasis
public import SchubertCounting.Paper.CountingFPOptEchelon
public import SchubertCounting.Paper.CountingRankRoundSpan
public import SchubertCounting.Paper.CountingFPNormRank

/-!
# The reduced column basis of a rectangular output

Select the independent columns, then normalize on the first independent rows. If the
output came from a smaller division ring, the selected minor is already invertible there.
The reduced basis then has the same range over the smaller ring, with the same pivots.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix Module SkewFields

variable {D : Type*} [DivisionRing D] {p q u : ℕ}

/-- The independent columns in increasing order. -/
noncomputable def selectedBasisMatrix (B : Matrix (Fin p) (Fin q) D) :
    Matrix (Fin p) (Fin (rightRank B)) D :=
  B.submatrix id (colBasisIdx B)

/-- The first independent rows of the selected column basis. -/
noncomputable def normalizeBasisRows (B : Matrix (Fin p) (Fin q) D) :
    Fin (rightRank B) → Fin p :=
  echelonRows (selectedBasisMatrix B) (colBasis_full B)

/-- The reduced basis has the original column range and the identity minor on its pivot
rows, with zeros before each pivot. -/
structure IsNormalizedBasisOf (B : Matrix (Fin p) (Fin q) D)
    (U : Matrix (Fin p) (Fin u) D) (rows : Fin u → Fin p) : Prop where
  /-- The basis spans the original output. -/
  range_eq : LinearMap.range (mulVecRight U) = LinearMap.range (mulVecRight B)
  /-- The pivot rows occur in increasing order. -/
  strictMono : StrictMono rows
  /-- The pivot minor is the identity. -/
  identity : U.submatrix rows id = 1
  /-- Every entry before a column's pivot is zero. -/
  zero_above : ∀ {i j}, i < rows j → U i j = 0

private theorem range_mul_right_inv (C : Matrix (Fin p) (Fin u) D)
    {J S : Matrix (Fin u) (Fin u) D} (hinv : J * S = 1) :
    LinearMap.range (mulVecRight (C * J)) = LinearMap.range (mulVecRight C) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨J *ᵥ x, mulVec_mulVec x C J⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨S *ᵥ x, ?_⟩
    change (C * J) *ᵥ (S *ᵥ x) = C *ᵥ x
    rw [← mulVec_mulVec (S *ᵥ x) C J, mulVec_mulVec x J S, hinv, one_mulVec]

/-- Normalizing the selected basis preserves the span and gives the echelon conditions. -/
theorem normalizeBasisMatrix_spec (B : Matrix (Fin p) (Fin q) D)
    {Mi : Matrix (Fin (rightRank B)) (Fin (rightRank B)) D}
    (h₁ : (selectedBasisMatrix B).submatrix (normalizeBasisRows B) id * Mi = 1)
    (h₂ : Mi * (selectedBasisMatrix B).submatrix (normalizeBasisRows B) id = 1) :
    IsNormalizedBasisOf B (selectedBasisMatrix B * Mi) (normalizeBasisRows B) :=
  ⟨(range_mul_right_inv (selectedBasisMatrix B) h₂).trans (colBasis_range B),
    echelonRows_strictMono (selectedBasisMatrix B) (colBasis_full B),
    echelonRows_identity (selectedBasisMatrix B) (colBasis_full B) h₁,
    echelonRows_zero (selectedBasisMatrix B) (colBasis_full B) h₁⟩

/-- A normalized basis obtained after embedding a division ring comes from that division
ring. The pivot minor inverse and the range equality can both be witnessed there. -/
theorem normalizeBasisMatrix_of_map {E : Type*} [DivisionRing E] (φ : D →+* E)
    (A : Matrix (Fin p) (Fin q) D) :
    let B := A.map φ
    let C := selectedBasisMatrix B
    let rows := normalizeBasisRows B
    ∃ N : Matrix (Fin p) (Fin (rightRank B)) D,
      ∃ Mi : Matrix (Fin (rightRank B)) (Fin (rightRank B)) E,
        C.submatrix rows id * Mi = 1 ∧ Mi * C.submatrix rows id = 1 ∧
        IsNormalizedBasisOf A N rows ∧ N.map φ = C * Mi := by
  intro B C rows
  let C₀ := A.submatrix id (colBasisIdx B)
  let M := C₀.submatrix rows id
  have hc : C₀.map φ = C := rfl
  have hm : M.map φ = C.submatrix rows id := rfl
  have hfull : rightRank C = rightRank B := colBasis_full B
  have hunit : IsUnit (M.map φ) := by
    rw [hm]
    exact echelonRows_isUnit C hfull
  have hunit₀ : IsUnit M :=
    (FPNormRank.rightRank_eq_iff_isUnit M).1 ((rightRank_map_ringHom φ M).symm.trans
      ((FPNormRank.rightRank_eq_iff_isUnit (M.map φ)).2 hunit))
  obtain ⟨U, hU⟩ := hunit₀
  let J : Matrix (Fin (rightRank B)) (Fin (rightRank B)) D := ↑U⁻¹
  have hJ₁ : M * J = 1 := by rw [← hU]; exact Units.mul_inv U
  have hJ₂ : J * M = 1 := by rw [← hU]; exact Units.inv_mul U
  let Mi := J.map φ
  have hMi₁ : C.submatrix rows id * Mi = 1 := by
    change C.submatrix rows id * J.map φ = 1
    rw [← hm, ← Matrix.map_mul (f := φ), hJ₁, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hMi₂ : Mi * C.submatrix rows id = 1 := by
    change J.map φ * C.submatrix rows id = 1
    rw [← hm, ← Matrix.map_mul (f := φ), hJ₂, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hN : (C₀ * J).map φ = C * Mi := by
    rw [Matrix.map_mul (f := φ), hc]
  have hC_le : LinearMap.range (mulVecRight C₀) ≤ LinearMap.range (mulVecRight A) := by
    rw [range_mulVecRight_eq_span, range_mulVecRight_eq_span]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨colBasisIdx B j, rfl⟩)
  have hRank : rightRank C₀ = rightRank A :=
    (rightRank_map_ringHom φ C₀).symm.trans
      ((congrArg rightRank hc).trans (hfull.trans (rightRank_map_ringHom φ A)))
  have hRange : LinearMap.range (mulVecRight C₀) = LinearMap.range (mulVecRight A) :=
    Submodule.eq_of_le_of_finrank_le hC_le hRank.ge
  refine ⟨C₀ * J, Mi, hMi₁, hMi₂, ?_, hN⟩
  refine ⟨(range_mul_right_inv C₀ hJ₂).trans hRange, echelonRows_strictMono C hfull, hJ₁, ?_⟩
  intro i j hij
  apply φ.injective
  change ((C₀ * J).map φ) i j = φ 0
  rw [hN, map_zero, echelonRows_zero C hfull hMi₁ hij]

end Counting.OptFP
