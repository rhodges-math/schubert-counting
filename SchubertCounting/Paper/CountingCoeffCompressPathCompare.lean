module

public import SchubertCounting.Paper.CountingCoeffCompressShift
public import SchubertCounting.Paper.CountingCoeffPathTensor

/-!
# Coefficients of Laurent paths

A common affine point gives a common full upper bidiagonal tuple for each path. Taking
the corner of the output specializes the Laurent coefficient to the scalar path in its
coefficient system. Full reduction suffices for the integral inverse of the normalized square.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {K E α ι : Type*} [Field K] [DivisionRing E] [Algebra K E]
  [Fintype α] [DecidableEq α] [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  {s n h : ℕ}

local notation "FreeSeries" => MNSeries (CostGroup ι 0) E

omit [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] in
private theorem tensor_scalar_path_apply
    (C : Option ι → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (A : (Matrix (Fin s × α) (Fin s × α) E)ˣ) (es : List (Option ι × α × α))
    (e : Fin h ≃ α × Fin (es.length + 1)) (a b : α) :
    (rankKronR (h := h) (replicateRow Unit u) *
        (pathTupleInverse C A es).submatrix (Equiv.prodCongr (.refl _) e)
          (Equiv.prodCongr (.refl _) e) * rankKronR (h := h) (replicateCol Unit v))
        ((), e.symm (a, 0)) ((), e.symm (b, Fin.last es.length)) =
      affinePathValue C (↑A⁻¹ : Matrix _ _ E) u v a es b := by
  rw [tensor_scalar_apply]
  simp only [Equiv.apply_symm_apply]
  have hc : copyBlock (pathTupleInverse C A es) (a, 0) (b, Fin.last es.length) =
      affinePath C (↑A⁻¹ : Matrix _ _ E) a es b :=
    Matrix.ext (pathTupleInverse_corner C A es a b)
  rw [hc]
  rfl

/-- The coefficient of a scalar Laurent path is the same path of the coefficient system. -/
theorem laurCoeff_affinePathValue (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (C' : Option ι → Matrix (Fin n) (Fin n) E) (u v : Fin s → Laur E) (u' v' : Fin n → E)
    (H : Option ι → Matrix α α K) (hH : H none = 1) (hC : ∀ f, IsIntMat (C f))
    (A : (Matrix (Fin s × α) (Fin s × α) (Laur E))ˣ) (hA : ↑A = tensMat C H)
    (A' : (Matrix (Fin n × α) (Fin n × α) E)ˣ) (hA' : ↑A' = tensMat C' H)
    (hRed : IsUnit (tensMat (fun f => redMat (C f)) H))
    {B : Matrix (Fin s) (Fin s) (Laur FreeSeries)} (hB : IsIntMat B)
    (hAB : letterPencilLaur C * B = 1)
    {B' : Matrix (Fin n) (Fin n) FreeSeries}
    (hAB' : evalDivisionPencil MNSeries.C C' magnusLetter * B' = 1)
    (j : ℤ)
    (hD : laurCoeffMat ((replicateRow Unit u).map (mapL MNSeries.C) * B *
        (replicateCol Unit v).map (mapL MNSeries.C)) j =
      (replicateRow Unit u').map MNSeries.C * B' * (replicateCol Unit v').map MNSeries.C)
    (a b : α) (es : List (Option ι × α × α)) :
    coeffL (affinePathValue C (↑A⁻¹ : Matrix _ _ (Laur E)) u v a es b) j =
      affinePathValue C' (↑A'⁻¹ : Matrix _ _ E) u' v' a es b := by
  let copyCount := Fintype.card (α × Fin (es.length + 1))
  let e : Fin copyCount ≃ α × Fin (es.length + 1) := (Fintype.equivFin _).symm
  let eₛ := Equiv.prodCongr (Equiv.refl (Fin s)) e
  let eₙ := Equiv.prodCongr (Equiv.refl (Fin n)) e
  let Z := pathTuple H es
  let Y : Option ι → Matrix (Fin copyCount) (Fin copyCount) E :=
    fun f => ((Z f).submatrix e e).map (algebraMap K E)
  have hY (f : Option ι) (p q : Fin copyCount) (c : E) :
      Commute (Y f p q) ((RingHom.id E) c) := Algebra.commute_algebraMap_left _ _
  have hY0 : IsUnit (Y none) :=
    ((pathTuple_none_isUnit H hH es).map (Matrix.reindexRingEquiv K e.symm)).map
      (algebraMap K E).mapMatrix
  let T := (pathTupleInverse C A es).submatrix eₛ eₛ
  let T' := (pathTupleInverse C' A' es).submatrix eₙ eₙ
  have hQT : letterTensorLaur (RingHom.id E) C Y * T = 1 := by
    unfold Y T eₛ
    rw [letterTensorLaur_eq_tensMat_reindex, Matrix.submatrix_mul_equiv,
      (pathTupleInverse_mul C H A hA es).2, Matrix.submatrix_one_equiv]
  have hQT' : divisionPencilTensor (RingHom.id E) C' Y * T' = 1 := by
    unfold Y T' eₙ
    rw [divisionPencilTensor_eq_tensMat_reindex, Matrix.submatrix_mul_equiv,
      (pathTupleInverse_mul C' H A' hA' es).2, Matrix.submatrix_one_equiv]
  have hFullRed : IsUnit (redMat (letterTensorLaur (RingHom.id E) C Y)) := by
    rw [redMat_letterTensorLaur _ _ _ hC]
    unfold Y
    rw [divisionPencilTensor_eq_tensMat_reindex]
    obtain ⟨R, hR⟩ := hRed
    obtain ⟨hl, hr⟩ := pathTupleInverse_mul (fun f => redMat (C f)) H R hR es
    have hw : IsUnit (tensMat (fun f => redMat (C f)) Z) :=
      ⟨⟨_, _, hr, hl⟩, rfl⟩
    exact hw.map (Matrix.reindexRingEquiv E eₛ.symm)
  obtain ⟨-, Ti, hTi, -, hi⟩ :=
    isIntUnit_of_isUnit_redMat (isIntMat_letterTensorLaur _ _ _ hC) hFullRed
  have hT : IsIntMat T := by
    suffices T = Ti by rwa [this]
    calc T = (Ti * letterTensorLaur (RingHom.id E) C Y) * T := by rw [hi, Matrix.one_mul]
         _ = Ti := by rw [Matrix.mul_assoc, hQT, Matrix.mul_one]
  have hEq := laurCoeffMat_eq_at_tensor_of_shift (RingHom.id E) C C'
    (replicateRow Unit u) (replicateCol Unit v) (replicateRow Unit u') (replicateCol Unit v')
    hC Y hY hY0 j hB hAB hAB' hD hT hQT hQT'
  have hid (x : Laur E) : mapL (RingHom.id E) x = x :=
    laur_ext fun d => coeffL_mapL (φ := RingHom.id E) x d
  have hu : (replicateRow Unit u).map (mapL (RingHom.id E)) = replicateRow Unit u :=
    Matrix.ext fun i k => hid _
  have hv : (replicateCol Unit v).map (mapL (RingHom.id E)) = replicateCol Unit v :=
    Matrix.ext fun i k => hid _
  rw [hu, hv, tensorBorderBlock_id_one, tensorBorderBlock_id_one] at hEq
  have he := congrArg (fun M : Matrix _ _ E =>
    M ((), e.symm (a, 0)) ((), e.symm (b, Fin.last es.length))) hEq
  change coeffL ((rankKronR (h := copyCount) (replicateRow Unit u) * T *
    rankKronR (h := copyCount) (replicateCol Unit v))
    ((), e.symm (a, 0)) ((), e.symm (b, Fin.last es.length))) j =
      (rankKronR (h := copyCount) (replicateRow Unit u') * T' *
        rankKronR (h := copyCount) (replicateCol Unit v'))
        ((), e.symm (a, 0)) ((), e.symm (b, Fin.last es.length)) at he
  unfold T T' eₛ eₙ at he
  rw [tensor_scalar_path_apply, tensor_scalar_path_apply] at he
  exact he

end Counting
