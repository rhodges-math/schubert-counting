module

public import SchubertCounting.Paper.CountingPerturbCenterChart

/-! # The anchor change

For a constant invertible matrix `B` over `ℂ` we have
`Φ_{ej}(ξ, η)[B] = Φ_{ej}(ξ, B η B⁻¹)[I_h] B`, where conjugation acts on every matrix
of the second list. Indeed, solve with input `I_h` at `j`, all other inputs zero, and with the
conjugated second list. Right multiplication of each source and target block by `B` restores the
original second list in (2.10) and gives input `B` at `j`; the anchor change follows by
uniqueness.

* `blockOut_mul_right`: right multiplication of the source by `B` against `Y⁻¹` is right
  multiplication of the target against `B Y⁻¹ B⁻¹`;
* `respBlock_mul_right`: `Φ[M B]` for `Y⁻¹` is `Φ[M] B` for `B Y⁻¹ B⁻¹`, any input `M`;
* `conjHom B Bi`: conjugation by a unit `B` as a ring endomorphism of the blocks;
  `chartVarYi_conj`: conjugating `η` conjugates the right chart.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {n : ℕ} {z : Equiv.Perm (Fin n)} {R : Type*} [CommRing R] {ℓ h d : ℕ}

/-- Right multiplication of every source block by `B` against `Y⁻¹` is right multiplication of
the target block by `B` against the conjugate `B Y⁻¹ B⁻¹`. -/
theorem blockOut_mul_right (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) {B Bi : Matrix (Fin h) (Fin h) R}
    (hB : Bi * B = 1) (S : AllowedPos z → Matrix (Fin ℓ) (Fin h) R) (e : LowerPos n) :
    blockOut X Yi (fun g => S g * B) e =
      blockOut X (Yi.map fun N => B * N * Bi) S e * B := by
  rw [blockOut, blockOut, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.map_apply]
  simp only [Matrix.mul_assoc, hB, Matrix.mul_one]

variable (L : Label n d)

/-- A response block vanishes on the zero input. -/
theorem respBlock_zero (X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R))
    (Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) (e : LowerPos n)
    (f : AllowedPos z) : respBlock z L X Yi e f 0 = 0 := by
  ext a c; simp [respBlock]

/-- The target of the input `M` at the anchor of `f` alone. -/
theorem blockOut_respSource_single {X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R)}
    {Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hU : IsUnit (anchorSq z L X Yi).det) (f : AllowedPos z) (M : Matrix (Fin ℓ) (Fin h) R)
    (e : LowerPos n) :
    blockOut X Yi (respSource z L X Yi (Pi.single f M)) e = respBlock z L X Yi e f M := by
  ext a c
  rw [(blockOut_respSource L hU _).2 e a c, Finset.sum_eq_single f]
  · simp
  · intro g _ hg
    rw [Pi.single_eq_of_ne hg, respBlock_zero]; rfl
  · simp

/-- **Right multiplication of inputs**: `Φ[M B]` against `Y⁻¹` is `Φ[M] B` against
`B Y⁻¹ B⁻¹`, for every input `M` and every unit `B`. -/
theorem respBlock_mul_right {X : Matrix (Fin n) (Fin n) (Matrix (Fin ℓ) (Fin ℓ) R)}
    {Yi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} {B Bi : Matrix (Fin h) (Fin h) R}
    (hB : Bi * B = 1) (hU : IsUnit (anchorSq z L X Yi).det)
    (hU' : IsUnit (anchorSq z L X (Yi.map fun N => B * N * Bi)).det) (e : LowerPos n)
    (f : AllowedPos z) (M : Matrix (Fin ℓ) (Fin h) R) :
    respBlock z L X Yi e f (M * B) =
      respBlock z L X (Yi.map fun N => B * N * Bi) e f M * B := by
  set Yi' := Yi.map fun N => B * N * Bi
  set S' := respSource z L X Yi' (Pi.single f M)
  have hS : (fun g => S' g * B) = respSource z L X Yi (Pi.single f (M * B)) := by
    refine eq_respSource L hU fun g => ?_
    rw [blockOut_mul_right X Yi hB, (blockOut_respSource L hU' _).1 g]
    by_cases hg : g = f
    · subst hg; simp
    · simp [Pi.single_eq_of_ne hg]
  rw [← blockOut_respSource_single L hU, ← hS, blockOut_mul_right X Yi hB,
    blockOut_respSource_single L hU']

variable {B Bi : Matrix (Fin h) (Fin h) R}

/-- Conjugation `N ↦ B N B⁻¹` by a unit `B`, as a ring endomorphism of the blocks. -/
def conjHom (B Bi : Matrix (Fin h) (Fin h) R) (hB : Bi * B = 1) (hB' : B * Bi = 1) :
    Matrix (Fin h) (Fin h) R →+* Matrix (Fin h) (Fin h) R where
  toFun N := B * N * Bi
  map_one' := by rw [Matrix.mul_one, hB']
  map_mul' N N' := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bi B, hB, Matrix.one_mul]
  map_zero' := by simp
  map_add' N N' := by simp [Matrix.mul_add, Matrix.add_mul]

section Chart

variable {a a' : Equiv.Perm (Fin n)} {K : Type*} [Field K] {σ : Type*}
variable {B Bi : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}

/-- **Conjugating the second list conjugates the right chart**:
`Y(y(I + BηB⁻¹))⁻¹ = B Y(y(I + η))⁻¹ B⁻¹` blockwise. -/
theorem chartVarYi_conj (hB : Bi * B = 1) (hB' : B * Bi = 1) (q : Fin d → K)
    (η : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)) :
    chartVarYi a a' z q (fun k => B * η k * Bi) =
      (chartVarYi a a' z q η).map fun N => B * N * Bi := by
  have h1 := shearListInv_map (conjHom B Bi hB hB') 1 (insertionWord a') (scanChoices a' z)
    (fun k => (C (yPart (paramCount a z) q k) : MvPowerSeries σ K) • (1 + η k))
  rw [chartVarYi, chartVarYi]
  refine (Eq.trans ?_ h1.symm)
  congr 1
  funext k
  simp only [Function.comp_apply, conjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hB']

/-- Conjugating a matrix without constant terms gives a matrix without constant terms. -/
theorem constantCoeff_conj (B Bi : Matrix (Fin h) (Fin h) (MvPowerSeries σ K))
    {η : Matrix (Fin h) (Fin h) (MvPowerSeries σ K)} (hη : ∀ i j, constantCoeff (η i j) = 0)
    (i j : Fin h) : constantCoeff ((B * η * Bi) i j) = 0 := by
  simp [Matrix.mul_apply, hη]

variable [Algebra ℂ K]

end Chart

end Counting
