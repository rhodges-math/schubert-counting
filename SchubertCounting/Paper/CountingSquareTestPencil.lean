module

public import SchubertCounting.Paper.CountingSquareTestDeform
public import SchubertCounting.Paper.CountingSquareTestKernel
public import SchubertCounting.Paper.CountingFoldedGeneric
public import SchubertCounting.Paper.CountingLetterRankTensor

/-! # The tensor pencil of the cyclic deformation

For coefficient matrices `A_i` over a division ring `E₁` with a homomorphism `g : E₁ → E₂` into a
division ring `E₂` over `L`, the cyclic pencil is `B(z) = ∑_i A_i ⊗ T_i(z)` over `E₂(z)`
(`sqCyclicPencil`), where `T_i(z)` are the cyclic deformations (`sqDeform`) and
`L[z] → E₂(z)` is `sqPolyMap`. Its expansion in `E₂((z))` is the affine matrix `P₀ + z P₁` of the
existing wrapped pencil (`sqCyclicPencil_series`), and the Frobenius symmetry of `T_i(z)` gives
`σ(B(z)) = J⁻¹ B(z) J` with `J = Id_a ⊗ J_z` (`sqCyclicPencil_frobenius`).
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m l a : ℕ}
variable {E₁ E₂ : Type*} [DivisionRing E₁] [DivisionRing E₂] [Algebra L E₂]

variable (L E₂) in
/-- Polynomials over `L` in `z` as elements of `E₂(z)`. -/
def sqPolyMap : L[X] →+* Frac E₂ Unit :=
  eval₂RingHom' ((foldedFractionConst (ι := Unit)).comp (algebraMap L E₂)) sqVar
    (fun _ => (sqVar_commute _).symm)

/-- Constants of `L[z]` go to constants of `E₂(z)`. -/
theorem sqPolyMap_C (x : L) :
    sqPolyMap L E₂ (C x) = foldedFractionConst (ι := Unit) (algebraMap L E₂ x) := by
  simp [sqPolyMap]

/-- The variable of `L[z]` goes to the central variable `z` of `E₂(z)`. -/
theorem sqPolyMap_X : sqPolyMap L E₂ X = sqVar := by
  simp [sqPolyMap]

/-- `B(z) = ∑_i A_i ⊗ T_i(z)` over `E₂(z)`, with the coefficient matrices mapped by `g`. -/
def sqCyclicPencil (σ : L ≃ₐ[K] L) (α : L) (Hh : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (g : E₁ →+* E₂) (A : Fin l → Matrix (Fin a) (Fin a) E₁) :
    Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) (Frac E₂ Unit) :=
  divisionPencilTensor ((foldedFractionConst (ι := Unit)).comp g) A
    (fun i => (sqDeform σ α (Hh i)).map (sqPolyMap L E₂))

/-- The cyclic diagonals `c_i`: the first columns of `P Ĥ_i P⁻¹`. -/
def sqDiagonals (σ : L ≃ₐ[K] L) (α : L) (Hh : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Fin l → Fin (m + 1) → L :=
  fun i p => foldedConjugate σ α (Hh i) p 0

/-- The expansion of `B(z)` in `E₂((z))` is the affine matrix `P₀ + z P₁` of the wrapped
pencil with the cyclic diagonals of the conjugated matrices. -/
theorem sqCyclicPencil_series (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective (fun p : Fin (m + 1) => (σ ^ p.val) α))
    (Hh : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₁ →+* E₂)
    (A : Fin l → Matrix (Fin a) (Fin a) E₁) :
    (sqCyclicPencil σ α Hh g A).map sqSeries =
      affZ (foldedWrapLower σ (sqDiagonals σ α Hh) fun i => (A i).map g)
        (foldedWrapUpper σ (sqDiagonals σ α Hh) fun i => (A i).map g) := by
  rw [← foldedWrap_affZ]
  have hT (i : Fin l) (r s : Fin (m + 1)) :
      sqSeries (sqPolyMap L E₂ (sqDeform σ α (Hh i) r s)) =
        MNSeries.C (algebraMap L E₂ (cycV1 σ (sqDiagonals σ α Hh i) r s)) *
          (if r < s then piPow 1 else 1) := by
    have hc : cycV1 σ (sqDiagonals σ α Hh i) = foldedConjugate σ α (Hh i) :=
      (foldedConjugate_eq_cycV1 σ α hα hσ (Hh i)).symm
    rw [sqDeform_apply, ← foldedConjugate_apply_coeff σ hσ α hα, hc]
    split_ifs <;> simp [sqPolyMap_C, sqPolyMap_X, sqSeries_const, sqSeries_var]
  refine Matrix.ext fun ⟨p, r⟩ ⟨q, s⟩ => ?_
  simp only [Matrix.map_apply, sqCyclicPencil, divisionPencilTensor, map_sum, map_mul,
    RingHom.comp_apply, sqSeries_const, hT, foldedWrapPencil, flatMat, foldedBlocks,
    Matrix.of_apply, Matrix.sum_apply, Matrix.scalar_apply, Matrix.diagonal_mul,
    foldedWrapped, RingHom.comp_apply]

private theorem sqTensor_eq_blocks {S : Type*} [DivisionRing S] {E : Type*} [DivisionRing E]
    (φ : E →+* S)
    (A : Fin l → Matrix (Fin a) (Fin a) E) (Y : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    divisionPencilTensor φ A Y = flatMat (foldedBlocks (fun i => (A i).map φ) Y) := by
  refine Matrix.ext fun ⟨p, r⟩ ⟨q, s⟩ => ?_
  simp [divisionPencilTensor, flatMat, foldedBlocks, Matrix.sum_apply, Matrix.scalar_apply,
    Matrix.diagonal_mul]

/-- The extension of the Frobenius to `E₂(z)` commutes with `L[z] → E₂(z)`. -/
theorem sqPolyMap_frobenius (σ : L ≃ₐ[K] L) (ρ : E₂ →+* E₂)
    (hρ : ∀ x : L, ρ (algebraMap L E₂ x) = algebraMap L E₂ (σ x)) :
    (mapCoeffs ρ).comp (sqPolyMap L E₂) = (sqPolyMap L E₂).comp (mapRingHom (σ : L →+* L)) := by
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · simp only [RingHom.comp_apply, sqPolyMap_C, foldedFraction_map_const, hρ, coe_mapRingHom,
      map_C]
    rfl
  · simp only [RingHom.comp_apply, sqPolyMap_X, coe_mapRingHom, map_X, mapCoeffs_sqVar]

/-- (7.29) for the cyclic pencil, from the Frobenius symmetry of `T_i(z)`: with `σ` extended to
`E₂(z)` by a ring endomorphism `ρ` of `E₂` that acts as `σ` on `L` and fixes the coefficients,
`σ(B(z)) = J⁻¹ B(z) J` with `J = Id_a ⊗ J_z`. -/
theorem sqCyclicPencil_frobenius (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (Hh : Fin l → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : E₁ →+* E₂)
    (A : Fin l → Matrix (Fin a) (Fin a) E₁) (ρ : E₂ →+* E₂)
    (hρ : ∀ x : L, ρ (algebraMap L E₂ x) = algebraMap L E₂ (σ x))
    (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q)) :
    (sqCyclicPencil σ α Hh g A).map (mapCoeffs ρ) =
      Ring.inverse (foldedRepeatHom (foldedShift sqVar)) * sqCyclicPencil σ α Hh g A *
        foldedRepeatHom (foldedShift sqVar) := by
  let ι := sqPolyMap L E₂
  let ψ : Frac E₂ Unit →+* Frac E₂ Unit := mapCoeffs ρ
  let φ := (foldedFractionConst (ι := Unit)).comp g
  let Jz := foldedShift (m := m) (sqVar : Frac E₂ Unit)
  let J := foldedRepeatHom (a := a) Jz
  have hJu : IsUnit J := (sqShift_isUnit sqVar_ne_zero).map foldedRepeatHom
  have hι : ψ.comp ι = ι.comp (mapRingHom (σ : L →+* L)) := sqPolyMap_frobenius σ ρ hρ
  have hJι : (foldedShift (m := m) (X : L[X])).map ι = Jz := by
    rw [foldedShift_map, sqPolyMap_X]
  have hφ (i : Fin l) : ((A i).map φ).map ψ = (A i).map φ := by
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.map_apply, φ, ψ, RingHom.comp_apply, foldedFraction_map_const, hA]
  have hY (i : Fin l) : ((sqDeform σ α (Hh i)).map ι).map ψ =
      ((sqDeform σ α (Hh i)).map (mapRingHom (σ : L →+* L))).map ι := by
    rw [Matrix.map_map, Matrix.map_map]
    exact congrArg (fun f => (sqDeform σ α (Hh i)).map f) (congrArg DFunLike.coe hι)
  have hCentral (i j : Fin (m + 1)) (x : Frac E₂ Unit) : Commute (Jz i j) x := by
    dsimp only [Jz, foldedShift]
    split_ifs
    · exact sqVar_commute x
    · exact Commute.one_left _
    · exact Commute.zero_left _
  have hMul : J * (sqCyclicPencil σ α Hh g A).map ψ = sqCyclicPencil σ α Hh g A * J := by
    simp only [sqCyclicPencil, sqTensor_eq_blocks]
    rw [foldedBlocks_map, foldedBlocks_mul_left _ _ _ hCentral, foldedBlocks_mul_right]
    congr 2
    · funext i
      exact hφ i
    · funext i
      have h2 := congrArg ι.mapMatrix (sqDeform_frobenius σ hσ α (Hh i))
      simp only [RingHom.mapMatrix_apply, map_mul] at h2
      rw [hJι] at h2
      exact (congrArg (Jz * ·) (hY i)).trans h2
  change (sqCyclicPencil σ α Hh g A).map ψ = Ring.inverse J * sqCyclicPencil σ α Hh g A * J
  rw [mul_assoc, ← hMul, ← mul_assoc, Ring.inverse_mul_cancel _ hJu, one_mul]

end

end Counting
