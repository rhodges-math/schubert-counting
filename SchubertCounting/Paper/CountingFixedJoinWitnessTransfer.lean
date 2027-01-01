module

public import SchubertCounting.Paper.CountingFixedJoinWitnessCascade

/-! # Transferring exact witness identities through the passive split tube -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E S D ι m n p q : Type} [Field E] [Field S] [DivisionRing D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m] {h bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

private theorem piScale_mul_affine {T : Type} [DivisionRing T] {l c s : Type*} [Fintype c]
    (d : ℤ) (M : Matrix l c (Laur T)) (N : Matrix c s (Laur T)) :
    piScale d M * N = piScale d (M * N) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem affineOutput_piScale {D₀ T : Type} {r t a b : Type*} [DivisionRing D₀]
    [DivisionRing T]
    [Fintype r] [Fintype t] (φ : D₀ →+* T) (d : ℤ)
    (U : Matrix a r (Laur D₀)) (A : Matrix r t (Laur T)) (V : Matrix t b (Laur D₀)) :
    (piScale d U).map (mapL φ) * A * V.map (mapL φ) =
      piScale d (U.map (mapL φ) * A * V.map (mapL φ)) := by
  have hMap : (piScale d U).map (mapL φ) = piScale d (U.map (mapL φ)) := by
    refine Matrix.ext fun i j => ?_
    simp only [piScale, Matrix.of_apply, Matrix.map_apply, map_mul, mapL_piPow]
  rw [hMap, piScale_mul_affine d (U.map (mapL φ)) A, piScale_mul_affine]

/-- A zero output at the full passive split evaluation remains zero in the free
Laurent realization. Arbitrary Laurent shifts reduce zero reflection to integrality. -/
theorem exists_zero_freeWitness_of_split (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h)
    (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card m + 1 ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (A : (Matrix m m (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hZero : U.map (mapL φ) * (A⁻¹).val * V.map (mapL φ) = 0) :
    ∃ J : (Matrix m m (Laur G))ˣ, J.val = letterPencilLaur C ∧
      U.map inc * (J⁻¹).val * V.map inc = 0 := by
  obtain ⟨J, hJ, -⟩ := exists_integral_freeWitness_of_split ρ φ ψ hφ Y hh hFull hm C U V A hA
    (hZero.symm ▸ fun _ _ => isIntL_zero)
  refine ⟨J, hJ, Matrix.ext fun i j => laur_ext fun a => ?_⟩
  let b := -a - 1
  have hint : IsIntMat ((piScale b U).map (mapL φ) * (A⁻¹).val * V.map (mapL φ)) := by
    rw [affineOutput_piScale, hZero]
    intro x y
    change IsIntL (piPow b * 0 : Laur D)
    rw [mul_zero]
    exact isIntL_zero
  obtain ⟨K, hK, hk⟩ := exists_integral_freeWitness_of_split ρ φ ψ hφ Y hh hFull hm C
    (piScale b U) V A hA hint
  have hKJ : K = J := Units.ext (hK.trans hJ.symm)
  rw [hKJ, affineOutput_piScale] at hk
  have hz := hk i j (-1) (by omega)
  change coeffL (piPow b * (U.map inc * (J⁻¹).val * V.map inc) i j) (-1) = 0 at hz
  rw [coeffL_piPow_mul, show (-1 : ℤ) - b = a by dsimp [b]; omega] at hz
  simpa only [Matrix.zero_apply, coeffL_zero] using hz

variable [Fintype n] [DecidableEq n]

/-- Two inverse outputs that agree at a full split passive tuple agree generically.
The comparison uses the direct-sum denominator of their difference. -/
theorem laurAffine_outputs_eq_of_splitEval (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h)
    (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card (m ⊕ n) + 1 ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (D₀ : Option ι → Matrix n n (Laur E))
    (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (U' : Matrix p n (Laur E)) (V' : Matrix n q (Laur E))
    (A : (Matrix m m (Laur D))ˣ) (B : (Matrix n n (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hB : B.val = evalDivisionPencil (mapL φ) D₀ (fun l => MNSeries.C (Y l)))
    (hEq : U.map (mapL φ) * (A⁻¹).val * V.map (mapL φ) =
      U'.map (mapL φ) * (B⁻¹).val * V'.map (mapL φ))
    (J : (Matrix m m (Laur G))ˣ) (K : (Matrix n n (Laur G))ˣ)
    (hJ : J.val = letterPencilLaur C) (hK : K.val = letterPencilLaur D₀) :
    U.map inc * (J⁻¹).val * V.map inc = U'.map inc * (K⁻¹).val * V'.map inc := by
  let Csum := affineCascadeCoeffs C D₀ 0
  let Usum := fromCols U (-U')
  let Vsum := fromRows V V'
  let Asum := affineCascadeUnit A B 0
  have hAsum : Asum.val = evalDivisionPencil (mapL φ) Csum (fun l => MNSeries.C (Y l)) := by
    change fromBlocks A.val (-(0 : Matrix m n (Laur D))) 0 B.val =
      evalDivisionPencil (mapL φ) Csum (fun l => MNSeries.C (Y l))
    rw [evalDivisionPencil_affineCascadeCoeffs, ← hA, ← hB, Matrix.map_zero _ (map_zero _)]
  have hZero : Usum.map (mapL φ) * (Asum⁻¹).val * Vsum.map (mapL φ) = 0 := by
    change (fromCols U (-U')).map (mapL φ) * (Asum⁻¹).val * (fromRows V V').map (mapL φ) = 0
    rw [fromCols_map, fromRows_map, Matrix.map_neg _ (map_neg _),
        affineCascade_difference, hEq, sub_self]
  obtain ⟨Jsum, hJsum, hsum⟩ :=
    exists_zero_freeWitness_of_split ρ φ ψ hφ Y hh hFull hm Csum Usum Vsum Asum hAsum hZero
  have hj : Jsum = affineCascadeUnit J K 0 := by
    apply Units.ext
    change Jsum.val = fromBlocks J.val (-(0 : Matrix m n (Laur G))) 0 K.val
    rw [hJsum, hJ, hK]
    change evalDivisionPencil inc Csum (fun l => MNSeries.C (magnusLetter l)) =
      fromBlocks _ _ _ _
    rw [evalDivisionPencil_affineCascadeCoeffs, Matrix.map_zero _ (map_zero _)]
    rfl
  change (fromCols U (-U')).map inc * (Jsum⁻¹).val * (fromRows V V').map inc = 0 at hsum
  rw [hj, fromCols_map, fromRows_map, Matrix.map_neg _ (map_neg _),
      affineCascade_difference] at hsum
  exact sub_eq_zero.mp hsum

end Counting.FixedJoin
