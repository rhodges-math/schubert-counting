module

public import SchubertCounting.Paper.CountingFPNormRankKernel
public import SchubertCounting.Paper.CountingFPOptEchelonNorm

/-!
# The affine system of a kernel projector

Adjoin the pivot unknowns and an identity equation for the input vector. Solving the
selected output equations sets the pivot correction. The resulting output is the input
plus that correction in the pivot columns.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix

variable {K : Type*} [Field K] {g m p q r : ℕ}
  (sys : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p))
  (R : Fin r → Fin p) (S : Fin r → Fin q)

/-- A bordered system for the kernel projector. -/
def kernelLinBlocks : LinSystem K (Fin g) ((Fin m ⊕ Fin r) ⊕ Fin q) (Fin q) (Fin q) where
  Q₀ := fromBlocks (fromBlocks sys.Q₀ (-(sys.B.submatrix id S)) (sys.C.submatrix R id) 0)
    (fromRows (-sys.B) 0) 0 1
  Qℓ := fun l => fromBlocks (fromBlocks (sys.Qℓ l) 0 0 0) 0 0 0
  B := fromRows 0 1
  C := fromCols (fromCols 0 (pivotInject S)) 1

/-- Number the projector's states by the original states, pivot states, and identity states. -/
def kernelIndex (m r q : ℕ) : Fin (m + r + q) ≃ (Fin m ⊕ Fin r) ⊕ Fin q :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- The numbered kernel projector system. -/
def kernelLin :
    LinSystem K (Fin g) (Fin (m + r + q)) (Fin q) (Fin q) :=
  reixSys (kernelLinBlocks sys R S) (kernelIndex m r q) (Equiv.refl _) (Equiv.refl _)

variable (a : Fin g → ℤ)

private theorem kernelLinBlocks_square :
    (kernelLinBlocks sys R S).square a =
      fromBlocks (fromBlocks (sys.square a) (-(sys.inMat a).submatrix id S)
        ((sys.outMat a).submatrix R id) 0) (fromRows (-sys.inMat a) 0) 0 1 := by
  apply Matrix.ext
  rintro ((i | i) | i) ((j | j) | j) <;>
    simp [kernelLinBlocks, LinSystem.square, LinSystem.inMat, LinSystem.outMat, affMat, affSeries,
      Matrix.one_apply]

private theorem kernelLinBlocks_in :
    (kernelLinBlocks sys R S).inMat a = fromRows (0 : Matrix (Fin m ⊕ Fin r) (Fin q) _) 1 := by
  ext (i | i) j <;> simp [kernelLinBlocks, LinSystem.inMat, Matrix.one_apply]

private theorem kernelLinBlocks_out :
    (kernelLinBlocks sys R S).outMat a = fromCols (fromCols (0 : Matrix (Fin q) (Fin m) _)
      (pivotInject S)) 1 := by
  ext i ((j | j) | j) <;> simp [kernelLinBlocks, LinSystem.outMat, pivotInject, Matrix.one_apply]

private theorem pivotBlock_eq {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)} :
    (sys.outMat a).submatrix R id * Qi * (sys.inMat a).submatrix id S =
      (sys.outMat a * Qi * sys.inMat a).submatrix R S := by
  rw [← mul_pivotInject S, ← Matrix.mul_assoc, submatrix_mul_rows, submatrix_mul_rows,
    mul_pivotInject S]
  rfl

private theorem kernelLinBlocks_unit
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (hQ : Qi * sys.square a = 1) (hP : IsUnit ((sys.outMat a * Qi * sys.inMat a).submatrix R S)) :
    IsUnit ((kernelLinBlocks sys R S).square a) := by
  rw [kernelLinBlocks_square]
  rw [← pivotBlock_eq sys R S a] at hP
  let A := fromBlocks (sys.square a) (-(sys.inMat a).submatrix id S)
    ((sys.outMat a).submatrix R id) 0
  let B := fromRows (-sys.inMat a) (0 : Matrix (Fin r) (Fin q) _)
  change IsUnit (fromBlocks A B 0 1)
  have hUnit : IsUnit A := OptFP.isUnit_echelonBorder ((sys.inMat a).submatrix id S)
    ((sys.outMat a).submatrix R id) hQ hP
  refine (isUnit_iff_mulVec_eq_zero _).2 fun w hw => ?_
  rw [fromBlocks_mulVec] at hw
  have ht : A *ᵥ (w ∘ Sum.inl) + B *ᵥ (w ∘ Sum.inr) = 0 :=
    funext fun i => congrFun hw (Sum.inl i)
  have hb : (0 : Matrix (Fin q) (Fin m ⊕ Fin r) _) *ᵥ (w ∘ Sum.inl) +
      (1 : Matrix (Fin q) (Fin q) _) *ᵥ (w ∘ Sum.inr) = 0 :=
    funext fun i => congrFun hw (Sum.inr i)
  rw [zero_mulVec, zero_add, one_mulVec] at hb
  rw [hb, mulVec_zero, add_zero] at ht
  have h0 := (isUnit_iff_mulVec_eq_zero _).1 hUnit _ ht
  funext i
  cases i with
  | inl i => exact congrFun h0 i
  | inr i => exact congrFun hb i

private theorem kernelLinBlocks_value
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (hQ : sys.square a * Qi = 1) {Pi : Matrix (Fin r) (Fin r) (SeriesField K (Fin g) a)}
    (hP : (sys.outMat a * Qi * sys.inMat a).submatrix R S * Pi = 1)
    {Wi : Matrix ((Fin m ⊕ Fin r) ⊕ Fin q) ((Fin m ⊕ Fin r) ⊕ Fin q)
      (SeriesField K (Fin g) a)} (hWi : Wi * (kernelLinBlocks sys R S).square a = 1) :
    (kernelLinBlocks sys R S).outMat a * Wi * (kernelLinBlocks sys R S).inMat a =
      kernelProj (sys.outMat a * Qi * sys.inMat a) R S Pi := by
  let M := sys.outMat a * Qi * sys.inMat a
  let B := sys.inMat a
  let P := B.submatrix id S
  let C := (sys.outMat a).submatrix R id
  have hPC : C * Qi * P * Pi = 1 := by rwa [pivotBlock_eq sys R S a]
  have hM : M.submatrix R id = C * Qi * B := by rw [submatrix_mul_rows, submatrix_mul_rows]
  rw [Matrix.ext_iff_mulVec]
  intro x
  let u := -(Pi *ᵥ (M.submatrix R id *ᵥ x))
  let y := Qi *ᵥ (B *ᵥ x + P *ᵥ u)
  have hy : sys.square a *ᵥ y = B *ᵥ x + P *ᵥ u := by
    change sys.square a *ᵥ (Qi *ᵥ _) = _
    rw [mulVec_mulVec, hQ, one_mulVec]
  have hz : C *ᵥ y = 0 := by
    change C *ᵥ (Qi *ᵥ (B *ᵥ x + P *ᵥ u)) = _
    simp only [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc]
    change (C * Qi * B) *ᵥ x + (C * Qi * P) *ᵥ (-(Pi *ᵥ (M.submatrix R id *ᵥ x))) = _
    rw [← hM, mulVec_neg, mulVec_mulVec, hPC, one_mulVec, add_neg_cancel]
  let w := Sum.elim (Sum.elim y u) x
  have he : (kernelLinBlocks sys R S).square a *ᵥ w =
      (kernelLinBlocks sys R S).inMat a *ᵥ x := by
    rw [kernelLinBlocks_square, kernelLinBlocks_in, fromBlocks_mulVec, fromRows_mulVec]
    simp only [w, Sum.elim_comp_inl, Sum.elim_comp_inr, fromBlocks_mulVec, fromRows_mulVec,
      zero_mulVec, zero_add, add_zero, one_mulVec]
    have htop : (sys.square a *ᵥ y + (-P) *ᵥ u) + (-B) *ᵥ x = 0 := by
      rw [hy, neg_mulVec, neg_mulVec]
      abel
    funext i
    rcases i with ((i | i) | i)
    · exact congrFun htop i
    · change (C *ᵥ y) i + 0 = 0
      rw [add_zero]
      exact congrFun hz i
    · rfl
  have hx : Wi *ᵥ ((kernelLinBlocks sys R S).inMat a *ᵥ x) = w := by
    rw [← he, mulVec_mulVec, hWi, one_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hx, kernelLinBlocks_out]
  simp only [w, fromCols_mulVec_sumElim, zero_mulVec, zero_add, one_mulVec]
  rw [kernelProj, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  change pivotInject S *ᵥ (-(Pi *ᵥ (M.submatrix R id *ᵥ x))) + x =
    x - pivotInject S *ᵥ (Pi *ᵥ (M.submatrix R id *ᵥ x))
  rw [mulVec_neg, sub_eq_add_neg, add_comm]

/-- The projector's square is invertible and its output is the prescribed kernel projector. -/
theorem kernelLin_realizes
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (hQ₁ : sys.square a * Qi = 1) (hQ₂ : Qi * sys.square a = 1)
    {Pi : Matrix (Fin r) (Fin r) (SeriesField K (Fin g) a)}
    (hP₁ : (sys.outMat a * Qi * sys.inMat a).submatrix R S * Pi = 1)
    (hP₂ : Pi * (sys.outMat a * Qi * sys.inMat a).submatrix R S = 1) :
    ∃ Wi : Matrix (Fin (m + r + q)) (Fin (m + r + q)) (SeriesField K (Fin g) a),
      (kernelLin sys R S).square a * Wi = 1 ∧ Wi * (kernelLin sys R S).square a = 1 ∧
      (kernelLin sys R S).outMat a * Wi * (kernelLin sys R S).inMat a =
        kernelProj (sys.outMat a * Qi * sys.inMat a) R S Pi := by
  have hP : IsUnit ((sys.outMat a * Qi * sys.inMat a).submatrix R S) :=
    ⟨⟨_, Pi, hP₁, hP₂⟩, rfl⟩
  obtain ⟨W, hW⟩ := kernelLinBlocks_unit sys R S a hQ₂ hP
  let Wi : Matrix ((Fin m ⊕ Fin r) ⊕ Fin q) ((Fin m ⊕ Fin r) ⊕ Fin q)
      (SeriesField K (Fin g) a) := ↑W⁻¹
  have hL : (kernelLinBlocks sys R S).square a * Wi = 1 := by
    rw [← hW]
    exact Units.mul_inv W
  have hR : Wi * (kernelLinBlocks sys R S).square a = 1 := by
    rw [← hW]
    exact Units.inv_mul W
  let e := kernelIndex m r q
  refine ⟨Wi.submatrix e e, ?_, ?_, ?_⟩
  · rw [kernelLin, square_reixSys, submatrix_mul_equiv, hL, submatrix_one_equiv]
  · rw [kernelLin, square_reixSys, submatrix_mul_equiv, hR, submatrix_one_equiv]
  · rw [kernelLin, outMat_reixSys, inMat_reixSys, submatrix_mul_equiv, submatrix_mul_equiv]
    exact kernelLinBlocks_value sys R S a hQ₁ hP₁ hR

end FPNormRank

end Counting

