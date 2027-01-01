module

public import SchubertCounting.Paper.CountingPerturbCenterResponse
public import SchubertCounting.Paper.CountingFormulaCoset
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! # Relative variations of the charts and the formal anchor system

At a scalar center `f ≠ 0` we use relative variations `f(I_h + ξ)`, with `ξ` a matrix of
variables. In the *forward map* we vary the two parameter lists and the anchor entries: we
solve the anchor rows of (2.10) for the allowed blocks of `S` and then evaluate all rows of (2.10).
At the center the anchor system acts on positions by `M_J(q)` and on each block by the identity.
Hence it is invertible as a formal linear system.

The variations are matrices `ξ_k` (`ℓ × ℓ`, left chart) and `η_k` (`h × h`, right chart) of power
series over a field `K` without constant terms; `x_k ↦ x_k(I_ℓ + ξ_k)`, `y_k ↦ y_k(I_h + η_k)`.
* `chartVarX`, `chartVarYi`: the block chart matrices `X(x(I + ξ))` and `Y(y(I + η))⁻¹`;
* `anchorSq_const`: the constant term of the anchor square is `M_J(q) ⊗ I`;
* `isUnit_anchorSq`: the anchor system is invertible when `det M_J(q) ≠ 0`, so the response
  maps `g_e = ∑_j t_j Φ_{ej}(ξ, η)[B_j]` of `CountingPerturbCenterResponse` are defined, for
  every `ℓ, h`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries
open scoped Kronecker

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type*} [Field K] {σ : Type*} {ℓ h : ℕ}

variable (a z) in
/-- The left chart with relative variations: `X(x(I_ℓ + ξ))`, a matrix of `ℓ × ℓ` blocks. -/
noncomputable def chartVarX {d : ℕ} (q : Fin d → K)
    (ξ : ℕ → Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries σ K)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries σ K)) :=
  shearX a z fun k => (C (xPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + ξ k)

variable (a a' z) in
/-- The inverse right chart with relative variations: `Y(y(I_h + η))⁻¹`, `h × h` blocks. -/
noncomputable def chartVarYi {d : ℕ} (q : Fin d → K)
    (η : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :=
  shearXInv a' z fun k => (C (yPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + η k)

/-- The anchor square commutes with ring maps. -/
theorem map_anchorSq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (L : Label n d) (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    (anchorSq z L X Yi).map φ =
      anchorSq z L (X.map (fun M => M.map φ)) (Yi.map fun M => M.map φ) := by
  ext p r; simp [anchorSq, blockSpaceMap]

/-- At the center the varied block is the scalar block. -/
theorem const_var {m : ℕ} (c : K) (ξ : Matrix (Fin m) (Fin m) (MvPowerSeries σ K))
    (hξ : ∀ i j, constantCoeff (ξ i j) = 0) :
    ((C c : MvPowerSeries σ K) • (1 + ξ)).map constantCoeff = Matrix.scalar (Fin m) c := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul,
    constantCoeff_C, map_add, hξ, add_zero, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- The left chart at the center: `X(x) ⊗ I_ℓ`. -/
theorem chartVarX_const {d : ℕ} (q : Fin d → K)
    {ξ : ℕ → Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries σ K)}
    (hξ : ∀ k i j, constantCoeff (ξ k i j) = 0) :
    (chartVarX a z q ξ).map (fun M => M.map constantCoeff) =
      (shearX a z (xPart (paramCount a z) q)).map (Matrix.scalar (Fin ℓ)) := by
  have h1 := shearList_map (RingHom.mapMatrix (constantCoeff (σ := σ) (R := K))) 1
    (insertionWord a) (scanChoices a z)
    (fun k => (C (xPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + ξ k))
  have h2 := shearList_map (Matrix.scalar (Fin ℓ) : K →+* _) 1 (insertionWord a)
    (scanChoices a z) (xPart (paramCount a z) q)
  have h3 : (⇑(RingHom.mapMatrix (constantCoeff (σ := σ) (R := K))) ∘ fun k =>
      (C (xPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + ξ k)) =
      ⇑(Matrix.scalar (Fin ℓ) : K →+* _) ∘ xPart (paramCount a z) q := by
    funext k
    simp only [Function.comp_apply, RingHom.mapMatrix_apply]
    exact const_var _ _ (hξ k)
  rw [h3, ← h2] at h1
  exact h1

/-- The inverse right chart at the center: `Y(y)⁻¹ ⊗ I_h`. -/
theorem chartVarYi_const {d : ℕ} (q : Fin d → K)
    {η : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hη : ∀ k i j, constantCoeff (η k i j) = 0) :
    (chartVarYi a a' z q η).map (fun M => M.map constantCoeff) =
      (shearXInv a' z (yPart (paramCount a z) q)).map (Matrix.scalar (Fin h)) := by
  have h1 := shearListInv_map (RingHom.mapMatrix (constantCoeff (σ := σ) (R := K))) 1
    (insertionWord a') (scanChoices a' z)
    (fun k => (C (yPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + η k))
  have h2 := shearListInv_map (Matrix.scalar (Fin h) : K →+* _) 1 (insertionWord a')
    (scanChoices a' z) (yPart (paramCount a z) q)
  have h3 : (⇑(RingHom.mapMatrix (constantCoeff (σ := σ) (R := K))) ∘ fun k =>
      (C (yPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + η k)) =
      ⇑(Matrix.scalar (Fin h) : K →+* _) ∘ yPart (paramCount a z) q := by
    funext k
    simp only [Function.comp_apply, RingHom.mapMatrix_apply]
    exact const_var _ _ (hη k)
  rw [h3, ← h2] at h1
  exact h1

/-- **At the center the anchor system acts on positions by `M_J(q)` and on each block by the
identity**: the constant term of the anchor square is `M_J(q) ⊗ I`. -/
theorem anchorSq_const (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    {ξ : ℕ → Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries σ K)}
    {η : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hξ : ∀ k i j, constantCoeff (ξ k i j) = 0) (hη : ∀ k i j, constantCoeff (η k i j) = 0) :
    (anchorSq z L (chartVarX a z q ξ) (chartVarYi a a' z q η)).map constantCoeff =
      ((paramMatrix a a' z q).submatrix (anchorRows z L) id) ⊗ₖ
        (1 : Matrix (Fin ℓ × Fin h) (Fin ℓ × Fin h) K) := by
  rw [map_anchorSq, chartVarX_const q hξ, chartVarYi_const q hη]
  ext ⟨f, i, c⟩ ⟨f', i', c'⟩
  simp only [anchorSq, blockSpaceMap, Matrix.submatrix_apply, id, Matrix.map_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply, paramMatrix,
    spaceMap, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all [mul_comm]

/-- **The anchor system is formally invertible**: when `det M_J(q) ≠ 0`, the anchor square of
the varied charts has a unit determinant, for all block sizes `ℓ, h`. -/
theorem isUnit_anchorSq [Algebra ℂ K] (L : Label n (numParams a a' z))
    {q : Fin (numParams a a' z) → K}
    (hΔ : MvPolynomial.aeval q (anchorDet a a' z L) ≠ 0)
    {ξ : ℕ → Matrix (Fin ℓ) (Fin ℓ) (MvPowerSeries σ K)}
    {η : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hξ : ∀ k i j, constantCoeff (ξ k i j) = 0) (hη : ∀ k i j, constantCoeff (η k i j) = 0) :
    IsUnit (anchorSq z L (chartVarX a z q ξ) (chartVarYi a a' z q η)).det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
    anchorSq_const L q hξ hη, det_kronecker, det_one, one_pow, mul_one]
  refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr ?_)
  have h := RingHom.map_det (MvPolynomial.aeval q : MvPolynomial _ ℂ →ₐ[ℂ] K).toRingHom
    (anchorMat a a' z L)
  rw [anchorDet] at hΔ
  have e : (MvPolynomial.aeval q : MvPolynomial _ ℂ →ₐ[ℂ] K).toRingHom.mapMatrix
      (anchorMat a a' z L) = (paramMatrix a a' z q).submatrix (anchorRows z L) id := by
    rw [RingHom.mapMatrix_apply, anchorMat, ← formalMatrix_map_aeval a a' z q]
    rfl
  rw [e] at h
  rw [← h]
  exact hΔ

end Counting
