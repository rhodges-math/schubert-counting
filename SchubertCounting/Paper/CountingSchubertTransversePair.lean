module

public import SchubertCounting.Paper.CountingConormalMotion
public import SchubertCounting.Paper.CountingConormalCriterion
public import SchubertCounting.Paper.CountingLocalPair
public import SchubertCounting.Paper.CountingDifferentialExistSolve
public import SchubertCounting.Paper.CountingLocalUpperKer
public import Mathlib.LinearAlgebra.Matrix.Unique

/-! # From transverse normal maps to the kernel of the Richardson pair chart -/

@[expose] public section

namespace Counting

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations
open BruhatIntervals BruhatIntervals.TypeA
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K
local notation "Blk" => Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) K)
local notation "End" => Module.End K (CoordinateSpace K n)

/-- The ring isomorphism between `1 × 1` matrices and scalars. -/
def oneBlockEquiv : Matrix (Fin 1) (Fin 1) K ≃+* K := Matrix.uniqueRingEquiv

/-- A matrix of scalar blocks, viewed as an ordinary scalar matrix. -/
def scalarBlockMatrix : Blk →+* Mat := oneBlockEquiv.toRingHom.mapMatrix

private theorem scalarBlockMatrix_injective :
    Function.Injective (scalarBlockMatrix : Blk →+* Mat) :=
  Matrix.map_injective oneBlockEquiv.injective

private theorem scalarBlockMatrix_upper {A : Blk} (hA : IsUpper A) :
    (scalarBlockMatrix A).IsUpperTriangular := by
  intro i j hij
  change oneBlockEquiv (A i j) = 0
  rw [hA i j hij, map_zero]

private theorem scalarBlockMatrix_lower {A : Blk} (hA : IsLowerTri A) :
    IsLowerTri (scalarBlockMatrix A) := by
  intro i j hij
  change oneBlockEquiv (A i j) = 0
  rw [hA i j hij, map_zero]

/-- In a column frame, a flag stabilizer is given by upper triangular conjugated matrices. -/
theorem conormal_frame_stabilizer_iff (G A : Mat) (hG : IsUnit G) :
    Matrix.toLin' A ∈ flagStabilizer (conormalFrameFlag G hG) ↔
      (G⁻¹ * A * G).IsUpperTriangular := by
  let e := G.toLinearEquiv' hG.invertible
  let b := (Pi.basisFun K (Fin n)).map e
  have hb (j : Fin (n + 1)) : b.flag j = (conormalFrameFlag G hG).step j := by
    dsimp only [b, e]
    rw [conormalFrameFlag, RingFlag.toFieldFlag_step, FlagVarieties.matrixFlag_step,
      Module.Basis.flag_map, Matrix.toLinearEquiv'_apply]
    rfl
  have hm : LinearMap.toMatrix b b (Matrix.toLin' A) = G⁻¹ * A * G := by
    dsimp only [b, e]
    rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right,
      Matrix.toLinearEquiv'_apply, Matrix.toLinearEquiv'_symm_apply,
      Matrix.invOf_eq_nonsing_inv, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
      ← Matrix.mulVecLin_mul, LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
      Matrix.mul_assoc]
  rw [flagStabilizer_basis_iff b hb, hm]
  rfl

/-- The permutation matrix of the order-reversing permutation is invertible. -/
theorem revPerm_isUnit : IsUnit (permBlock Fin.revPerm : Mat) :=
  IsUnit.of_mul_eq_one _ permBlock_rev_mul_self

private theorem revPerm_inv : (permBlock Fin.revPerm : Mat)⁻¹ = permBlock Fin.revPerm := by
  let P : Mat := permBlock Fin.revPerm
  change P⁻¹ = P
  have hP : P * P = 1 := permBlock_rev_mul_self
  calc
    P⁻¹ = P⁻¹ * (P * P) := by rw [hP, Matrix.mul_one]
    _ = P := Matrix.nonsing_inv_mul_cancel_left P P
      ((Matrix.isUnit_iff_isUnit_det P).mp revPerm_isUnit)

/-- The three reference flags of the pair problem, in the order standard, target and opposite. -/
noncomputable def pairReferenceFlags (T : Mat) (hT : IsUnit T) :
    Fin 3 → CompleteFlag K n :=
  ![conormalFrameFlag 1 isUnit_one, conormalFrameFlag T hT,
    conormalFrameFlag (permBlock Fin.revPerm) revPerm_isUnit]

private def liftScalarMatrix : Mat →+* Blk := oneBlockEquiv.symm.toRingHom.mapMatrix

private theorem scalarBlockMatrix_lift (B : Mat) : scalarBlockMatrix (liftScalarMatrix B) = B := by
  ext i j
  exact oneBlockEquiv.apply_symm_apply (B i j)

private theorem liftScalarMatrix_upper {A : Mat} (hA : A.IsUpperTriangular) :
    IsUpper (liftScalarMatrix A) := by
  intro i j hij
  change oneBlockEquiv.symm (A i j) = 0
  rw [hA hij, map_zero]

private theorem liftScalarMatrix_lower {A : Mat} (hA : IsLowerTri A) :
    IsLowerTri (liftScalarMatrix A) := by
  intro i j hij
  change oneBlockEquiv.symm (A i j) = 0
  rw [hA i j hij, map_zero]

private theorem scalar_chart_variation {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    {q : ℕ → Matrix (Fin 1) (Fin 1) K} (hq : ∀ j, IsUnit (q j))
    (A U L B C : Mat) (hU : U.IsUpperTriangular) (hL : IsLowerTri L)
    (hB : B.IsUpperTriangular) (hC : C.IsUpperTriangular)
    (eU : A * scalarBlockMatrix (chartMatrix a z q) =
      U * scalarBlockMatrix (chartMatrix a z q) + scalarBlockMatrix (chartMatrix a z q) * B)
    (eL : A * scalarBlockMatrix (chartMatrix a z q) =
      L * scalarBlockMatrix (chartMatrix a z q) + scalarBlockMatrix (chartMatrix a z q) * C) :
    ∃ (ξ : Fin (paramCount a z) → Matrix (Fin 1) (Fin 1) K) (β : Mat),
      β.IsUpperTriangular ∧
        scalarBlockMatrix (chartDiff (insertionWord a) (scanChoices a z) q (extendZero ξ)) =
          A * scalarBlockMatrix (chartMatrix a z q) +
            scalarBlockMatrix (chartMatrix a z q) * β := by
  let F := chartMatrix a z q
  have e : liftScalarMatrix U * F = liftScalarMatrix L * F + F * liftScalarMatrix (C - B) := by
    apply scalarBlockMatrix_injective
    simp only [map_mul, map_add, scalarBlockMatrix_lift, mul_sub]
    calc
      _ = A * scalarBlockMatrix F - scalarBlockMatrix F * B := by
        rw [eU]
        abel
      _ = _ := by rw [eL]; abel
  obtain ⟨ξ, β, hβ, eξ⟩ := chartTangentCover_chart hz hq (liftScalarMatrix_upper hU)
    (liftScalarMatrix_lower hL) (liftScalarMatrix_upper (Matrix.BlockTriangular.sub hC hB)) e
  refine ⟨ξ, scalarBlockMatrix β - B,
    Matrix.BlockTriangular.sub (scalarBlockMatrix_upper hβ) hB, ?_⟩
  calc
    _ = U * scalarBlockMatrix F + scalarBlockMatrix F * scalarBlockMatrix β := by
      simpa only [map_mul, map_add, scalarBlockMatrix_lift] using congrArg scalarBlockMatrix eξ
    _ = _ := by rw [eU, mul_sub]; abel

private theorem conjugate_cancel (T A : Mat) (hT : IsUnit T.det) :
    T * (T⁻¹ * A * T) * T⁻¹ = A := by
  rw [← Matrix.mul_assoc T (T⁻¹ * A) T, Matrix.mul_nonsing_inv_cancel_left T A hT,
    Matrix.mul_nonsing_inv_cancel_right T A hT]

private theorem decompose_normal_zero (F R A : Mat) (hF : IsUnit F) (hR : IsUnit R)
    (h : Matrix.toLin' A ∈ flagStabilizer (conormalFrameFlag F hF) ⊔
      flagStabilizer (conormalFrameFlag R hR)) :
    ∃ U β : Mat, U.IsUpperTriangular ∧ β.IsUpperTriangular ∧
      A * F = R * U * R⁻¹ * F + F * β := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := Submodule.mem_sup.mp h
  let x := LinearMap.toMatrix' X
  let y := LinearMap.toMatrix' Y
  let U := R⁻¹ * y * R
  let β := F⁻¹ * x * F
  have hU : U.IsUpperTriangular := (conormal_frame_stabilizer_iff R y hR).mp (by
    simpa only [y, Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix'] using hY)
  have hβ : β.IsUpperTriangular := (conormal_frame_stabilizer_iff F x hF).mp (by
    simpa only [x, Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix'] using hX)
  have hA : x + y = A := by
    simpa only [x, y, map_add, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin] using
      (congrArg (LinearMap.toMatrix' : End ≃ₗ[K] Mat) hXY)
  refine ⟨U, β, hU, hβ, ?_⟩
  have hY' : R * U * R⁻¹ = y := conjugate_cancel R y ((Matrix.isUnit_iff_isUnit_det _).mp hR)
  have hX' : F * β = x * F := by
    change F * (F⁻¹ * x * F) = x * F
    rw [Matrix.mul_assoc (F⁻¹) x F, Matrix.mul_nonsing_inv_cancel_left F _
      ((Matrix.isUnit_iff_isUnit_det _).mp hF)]
  rw [hY', hX', ← hA, add_mul, add_comm]

private theorem lower_inverse {T : Mat} (hT : IsUnit T) (hL : IsLowerTri T) : IsLowerTri T⁻¹ := by
  let : Invertible T := hT.invertible
  have hlower : T.BlockTriangular (fun i : Fin n => OrderDual.toDual i) :=
    fun i j hij => hL i j hij
  exact fun i j hij => (Matrix.blockTriangular_inv_of_blockTriangular hlower) hij

private theorem pair_transport_motion (F G T b bi M U β : Mat)
    (hT : IsUnit T.det) (hbi : b * bi = 1) (hib : bi * b = 1)
    (hpair : T * G = F * b)
    (he : M * F = T * U * T⁻¹ * F + F * β) :
    (T⁻¹ * M * T) * G = U * G + G * (bi * β * b) := by
  have hFG : T⁻¹ * F = G * bi := by
    calc
      _ = T⁻¹ * (F * b) * bi := by rw [Matrix.mul_assoc, Matrix.mul_assoc F, hbi, Matrix.mul_one]
      _ = _ := by rw [← hpair, Matrix.nonsing_inv_mul_cancel_left T G hT]
  have hTiT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  calc
    _ = T⁻¹ * M * (T * G) := by noncomm_ring
    _ = T⁻¹ * (M * F) * b := by rw [hpair]; noncomm_ring
    _ = T⁻¹ * T * U * (T⁻¹ * F) * b + (T⁻¹ * F) * β * b := by rw [he]; noncomm_ring
    _ = _ := by
      rw [hTiT, Matrix.one_mul, hFG]
      calc
        _ = U * (G * (bi * b)) + G * (bi * β * b) := by noncomm_ring
        _ = _ := by rw [hib, Matrix.mul_one]

/-- The transverse normal map supplies every target direction in the Richardson pair chart.
The balanced parameter count then gives the pair tangent isomorphism. -/
theorem pair_tangent_iso_of_normal {a a' z : Equiv.Perm (Fin n)}
    (p : ChartPoint K n 1 a a' z) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hF : IsUnit (scalarBlockMatrix p.gA)) (hT : IsUnit (scalarBlockMatrix p.T))
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (h : Function.Surjective (schubertNormalMap (conormalFrameFlag (scalarBlockMatrix p.gA) hF)
      (pairReferenceFlags (scalarBlockMatrix p.T) hT))) : PairTangentIso p := by
  apply pairTangentIso_of_exists p hz hdim
  intro N hN
  let F := scalarBlockMatrix p.gA
  let G := scalarBlockMatrix p.gB
  let T := scalarBlockMatrix p.T
  let b := scalarBlockMatrix p.b
  let J := conormalFrameFlag F hF
  let E := pairReferenceFlags T hT
  let S (i : Fin 3) := flagStabilizer J ⊔ flagStabilizer (E i)
  let N' := scalarBlockMatrix N
  let q (i : Fin 3) : SchubertNormal J (E i) :=
    (S i).mkQ (Matrix.toLin' (if i = 1 then N' else 0))
  obtain ⟨M, hM⟩ := h q
  let A := LinearMap.toMatrix' M
  have hmem (i : Fin 3) : Matrix.toLin' (A - if i = 1 then N' else 0) ∈ S i := by
    dsimp only [A]
    rw [map_sub, Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
    exact (Submodule.Quotient.eq (S i)).mp (congrFun hM i)
  have h0 : Matrix.toLin' A ∈ S 0 := by simpa using hmem 0
  have h1 : Matrix.toLin' (A - N') ∈ S 1 := by simpa using hmem 1
  have h2 : Matrix.toLin' A ∈ S 2 := by simpa using hmem 2
  obtain ⟨U, βU, hU, hβU, eU⟩ := decompose_normal_zero F 1 A hF isUnit_one h0
  have hI : (1 : Mat)⁻¹ = 1 := by
    simpa only [Matrix.mul_one] using
      Matrix.nonsing_inv_mul (1 : Mat) (by rw [Matrix.det_one]; exact isUnit_one)
  rw [hI, Matrix.one_mul, Matrix.mul_one] at eU
  obtain ⟨Ut, βUt, hUt, hβUt, eUt⟩ := decompose_normal_zero F T (A - N') hF hT h1
  let P : Mat := permBlock Fin.revPerm
  obtain ⟨Uc, βL, hUc, hβL, eL⟩ := decompose_normal_zero F P A hF revPerm_isUnit h2
  let L := P * Uc * P⁻¹
  have hL : IsLowerTri L := by
    change IsLowerTri (permBlock Fin.revPerm * Uc * (permBlock Fin.revPerm : Mat)⁻¹)
    rw [revPerm_inv]
    exact isLowerTri_rev_conj_upper hUc
  obtain ⟨bi, hbi, hib, hbi'⟩ := p.borel_b.exists_inv
  let B := scalarBlockMatrix bi
  have hB : B.IsUpperTriangular := scalarBlockMatrix_upper hbi.1
  have hb : b.IsUpperTriangular := scalarBlockMatrix_upper p.borel_b.1
  have hbi₀ : b * B = 1 := by simpa only [map_mul, map_one] using congrArg scalarBlockMatrix hbi'
  have hbi₁ : B * b = 1 := by simpa only [map_mul, map_one] using congrArg scalarBlockMatrix hib
  have hpair : T * G = F * b := by simpa only [map_mul] using congrArg scalarBlockMatrix p.pair
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  let A' := T⁻¹ * (A - N') * T
  let L' := T⁻¹ * (L - N') * T
  have hTlower : IsLowerTri T := scalarBlockMatrix_lower p.lower
  have hN'lower : IsLowerTri N' := scalarBlockMatrix_lower hN
  have hLN : IsLowerTri (L - N') := fun i j hij => by
    rw [Matrix.sub_apply, hL i j hij, hN'lower i j hij, sub_zero]
  have hL' : IsLowerTri L' := ((lower_inverse hT hTlower).mul hLN).mul hTlower
  have eL' : (A - N') * F = T * L' * T⁻¹ * F + F * βL := by
    rw [show T * L' * T⁻¹ = L - N' from conjugate_cancel T (L - N') hTdet, sub_mul, sub_mul, eL]
    abel
  have eUG := pair_transport_motion F G T b B (A - N') Ut βUt hTdet hbi₀ hbi₁ hpair eUt
  have eLG := pair_transport_motion F G T b B (A - N') L' βL hTdet hbi₀ hbi₁ hpair eL'
  obtain ⟨ξx, βx, hβx, ex⟩ := scalar_chart_variation hz p.unit_x A U L βU βL hU hL hβU hβL eU eL
  obtain ⟨ξy, βy, hβy, ey⟩ := scalar_chart_variation hz' p.unit_y A' Ut L' (B * βUt * b)
    (B * βL * b) hUt hL' ((hB.mul hβUt).mul hb) ((hB.mul hβL).mul hb) eUG eLG
  let β := B * βx * b - βy
  have hβ : β.IsUpperTriangular := Matrix.BlockTriangular.sub ((hB.mul hβx).mul hb) hβy
  refine ⟨(ξx, ξy), liftScalarMatrix β, liftScalarMatrix_upper hβ, ?_⟩
  apply scalarBlockMatrix_injective
  change scalarBlockMatrix
      (chartDiff _ _ p.x (extendZero ξx) * p.b - p.T * chartDiff _ _ p.y (extendZero ξy)) =
    scalarBlockMatrix (N * (p.gA * p.b) + p.gA * p.b * liftScalarMatrix β)
  simp only [map_sub, map_mul, map_add, scalarBlockMatrix_lift, ex, ey]
  have hTA : T * A' = (A - N') * T := by
    change T * (T⁻¹ * (A - N') * T) = _
    rw [← Matrix.mul_assoc T, Matrix.mul_nonsing_inv_cancel_left T _ hTdet]
  have hβx' : F * b * (B * βx * b) = F * βx * b := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b B, hbi₀, Matrix.one_mul]
  change (A * F + F * βx) * b - T * (A' * G + G * βy) = N' * (F * b) + F * b * β
  rw [mul_add T, ← Matrix.mul_assoc T A', hTA, Matrix.mul_assoc (A - N'), hpair]
  dsimp only [β]
  rw [mul_sub (F * b), hβx', ← Matrix.mul_assoc T G βy, hpair]
  noncomm_ring

end Counting
