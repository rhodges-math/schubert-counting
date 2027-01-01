module

public import SchubertCounting.Paper.CountingFixedJoinWitnessCompression

/-! # Specializing the equations of affine Laurent witnesses -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E S ι m n p q : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {h : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] in
private theorem tensorBorderBlock_laur_one {a b : Type*} (φ : E →+* S) (M : Matrix a b (Laur E)) :
    tensorBorderBlock (mapL φ) M (1 : Matrix (Fin h) (Fin h) (Laur S)) =
      rankKronR (M.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  by_cases hij : i.2 = j.2 <;> simp [tensorBorderBlock, rankKronR, Matrix.one_apply, hij]

/-- An identity of rectangular affine Laurent outputs persists at every common full
tensor point with identity constant letter. The denominators may have different sizes. -/
theorem laurAffine_outputs_eq_at_tensor (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (C : Option ι → Matrix m m (Laur E)) (D : Option ι → Matrix n n (Laur E))
    (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (U' : Matrix p n (Laur E)) (V' : Matrix n q (Laur E))
    (J : (Matrix m m (Laur G))ˣ) (K : (Matrix n n (Laur G))ˣ)
    (hJ : J.val = letterPencilLaur C) (hK : K.val = letterPencilLaur D)
    (A : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (B : (Matrix (n × Fin h) (n × Fin h) (Laur S))ˣ)
    (hA : A.val = letterTensorLaur φ C Y) (hB : B.val = letterTensorLaur φ D Y)
    (hg : U.map inc * (J⁻¹).val * V.map inc = U'.map inc * (K⁻¹).val * V'.map inc) :
    rankKronR (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ)) =
      rankKronR (U'.map (mapL φ)) * (B⁻¹).val * rankKronR (V'.map (mapL φ)) := by
  let F := (LetterCoefficients.costSeries (E := E) (0 : ι → ℤ)).outer (H := Multiplicative ℤ)
  let Y' := fun i => (Y i).map (MNSeries.C : S →+* Laur S)
  have hY' (i : Option ι) (a b : Fin h) (x : Laur E) :
      Commute (Y' i a b) (mapL φ x) := by
    apply laur_ext
    intro d
    change coeffL (MNSeries.C (Y i a b) * mapL φ x) d =
      coeffL (mapL φ x * MNSeries.C (Y i a b)) d
    rw [coeffL_C_mul, coeffL_mul_C, coeffL_mapL]
    exact (hY i a b (coeffL x d)).eq
  have h0 : IsUnit (Y' none) := by
    dsimp only [Y']
    rw [hY0, Matrix.map_one _ (map_zero _) (map_one _)]
    exact isUnit_one
  have hJ' : F.pencil C * (J⁻¹).val = 1 := by
    change letterPencilLaur C * (J⁻¹).val = 1
    rw [← hJ]
    exact J.mul_inv
  have hK' : F.pencil D * (K⁻¹).val = 1 := by
    change letterPencilLaur D * (K⁻¹).val = 1
    rw [← hK]
    exact K.mul_inv
  have hA' : divisionPencilTensor (mapL φ) C Y' * (A⁻¹).val = 1 := by
    change letterTensorLaur φ C Y * (A⁻¹).val = 1
    rw [← hA]
    exact A.mul_inv
  have hB' : divisionPencilTensor (mapL φ) D Y' * (B⁻¹).val = 1 := by
    change letterTensorLaur φ D Y * (B⁻¹).val = 1
    rw [← hB]
    exact B.mul_inv
  refine Matrix.ext fun i j => ?_
  let r : Unit → p := fun _ => i.1
  let c : Unit → q := fun _ => j.1
  have hg' : (U.submatrix r id).map inc * (J⁻¹).val * (V.submatrix id c).map inc =
      (U'.submatrix r id).map inc * (K⁻¹).val * (V'.submatrix id c).map inc := by
    refine Matrix.ext fun _ _ => ?_
    exact congrArg (fun M : Matrix p q (Laur G) => M i.1 j.1) hg
  have he := affine_outputs_eq_at_tensor F (mapL φ) C D (V.submatrix id c) (V'.submatrix id c)
    (U.submatrix r id) (U'.submatrix r id) Y' hY' h0 hJ' hK' hg' hA' hB'
  simp only [tensorBorderBlock_laur_one] at he
  exact congrArg (fun M : Matrix (Unit × Fin h) (Unit × Fin h) (Laur S) => M ((), i.2) ((), j.2)) he

end Counting.FixedJoin
