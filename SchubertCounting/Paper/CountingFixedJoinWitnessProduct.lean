module

public import SchubertCounting.Paper.CountingFixedJoinWitnessTransfer
public import SchubertCounting.Paper.CountingFixedJoinWitnessIdentity

/-! # Specialization of a product of affine Laurent outputs -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E S ι m n t p q : Type*} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype t] [DecidableEq t] {h : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- Place the triangular pair of evaluated pencils in the state-by-copy order. -/
noncomputable def affineCascadeTensorUnit
    (J : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (A : (Matrix (n × Fin h) (n × Fin h) (Laur S))ˣ) (B : Matrix (m × Fin h) (n × Fin h) (Laur S)) :
    (Matrix ((m ⊕ n) × Fin h) ((m ⊕ n) × Fin h) (Laur S))ˣ :=
  (affineCascadeUnit J A B).map (Matrix.reindexRingEquiv (Laur S)
    (Equiv.sumProdDistrib m n (Fin h)).symm).toMonoidHom

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The reordered cascade is the tensor evaluation of the affine cascade coefficients. -/
theorem affineCascadeTensorUnit_val (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (C : Option ι → Matrix m m (Laur E)) (D : Option ι → Matrix n n (Laur E))
    (B : Matrix m n (Laur E))
    (J : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (A : (Matrix (n × Fin h) (n × Fin h) (Laur S))ˣ)
    (hJ : J.val = letterTensorLaur φ C Y) (hA : A.val = letterTensorLaur φ D Y) :
    (affineCascadeTensorUnit J A (rankKronR (h := h) (B.map (mapL φ)))).val =
      letterTensorLaur φ (affineCascadeCoeffs C D B) Y := by
  let e := (Equiv.sumProdDistrib m n (Fin h)).symm
  have he := letterTensorLaur_affineCascadeCoeffs φ Y hY0 C D B
  rw [← hJ, ← hA] at he
  refine Matrix.ext fun i j => ?_
  change fromBlocks J.val (-(rankKronR (h := h) (B.map (mapL φ)))) 0 A.val (e.symm i) (e.symm j) = _
  have hij := congrArg
      (fun M : Matrix ((m × Fin h) ⊕ (n × Fin h)) ((m × Fin h) ⊕ (n × Fin h)) (Laur S) =>
    M (e.symm i) (e.symm j)) he
  change letterTensorLaur φ (affineCascadeCoeffs C D B) Y (e (e.symm i)) (e (e.symm j)) =
    fromBlocks J.val (-(rankKronR (h := h) (B.map (mapL φ)))) 0 A.val (e.symm i) (e.symm j) at hij
  simpa only [Equiv.apply_symm_apply] using hij.symm

/-- The reordered cascade's output is the composition with the constant coupling. -/
theorem affineCascadeTensorUnit_output
    (J : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (A : (Matrix (n × Fin h) (n × Fin h) (Laur S))ˣ)
    (B : Matrix (m × Fin h) (n × Fin h) (Laur S))
    (U : Matrix p m (Laur S)) (V : Matrix n q (Laur S)) :
    rankKronR (h := h) (fromCols U 0) * ((affineCascadeTensorUnit J A B)⁻¹).val *
      rankKronR (h := h) (fromRows 0 V) =
      rankKronR (h := h) U * (J⁻¹).val * B * (A⁻¹).val * rankKronR (h := h) V := by
  let e := (Equiv.sumProdDistrib m n (Fin h)).symm
  have hI : ((affineCascadeTensorUnit J A B)⁻¹).val.submatrix e e =
      ((affineCascadeUnit J A B)⁻¹).val := by
    refine Matrix.ext fun i j => ?_
    change ((affineCascadeUnit J A B)⁻¹).val (e.symm (e i)) (e.symm (e j)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hU : (rankKronR (h := h) (fromCols U 0)).submatrix id e =
      fromCols (rankKronR (h := h) U) 0 := by
    refine Matrix.ext fun i j => ?_
    rcases j with ⟨j, a⟩ | ⟨j, a⟩
    · change (if i.2 = a then U i.1 j else 0) = if i.2 = a then U i.1 j else 0
      by_cases ha : i.2 = a
      · simp only [ha, ite_true]
      · simp only [ha, ite_false]
    · change (if i.2 = a then (0 : Laur S) else 0) = 0
      simp only [ite_self]
  have hV : (rankKronR (h := h) (fromRows 0 V)).submatrix e id =
      fromRows 0 (rankKronR (h := h) V) := by
    refine Matrix.ext fun i j => ?_
    rcases i with ⟨i, a⟩ | ⟨i, a⟩
    · change (if a = j.2 then (0 : Laur S) else 0) = 0
      simp only [ite_self]
    · change (if a = j.2 then V i j.1 else 0) = if a = j.2 then V i j.1 else 0
      by_cases ha : a = j.2
      · simp only [ha, ite_true]
      · simp only [ha, ite_false]
  rw [← affineCascade_output J A B (rankKronR (h := h) U) (rankKronR (h := h) V), ← hI, ← hU, ← hV,
      Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- Once the component pencils are full, a generic identity between a composition and
a third affine output specializes at the common tensor point. -/
theorem affineProduct_eq_at_tensor (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (C : Option ι → Matrix m m (Laur E)) (D : Option ι → Matrix n n (Laur E))
    (F : Option ι → Matrix t t (Laur E))
    (U : Matrix p m (Laur E)) (B : Matrix m n (Laur E)) (V : Matrix n q (Laur E))
    (U' : Matrix p t (Laur E)) (V' : Matrix t q (Laur E))
    (J : (Matrix m m (Laur G))ˣ) (K : (Matrix n n (Laur G))ˣ) (L : (Matrix t t (Laur G))ˣ)
    (hJ : J.val = letterPencilLaur C) (hK : K.val = letterPencilLaur D)
    (hL : L.val = letterPencilLaur F)
    (J' : (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ)
    (K' : (Matrix (n × Fin h) (n × Fin h) (Laur S))ˣ)
    (L' : (Matrix (t × Fin h) (t × Fin h) (Laur S))ˣ)
    (hJ' : J'.val = letterTensorLaur φ C Y) (hK' : K'.val = letterTensorLaur φ D Y)
    (hL' : L'.val = letterTensorLaur φ F Y)
    (he : U.map inc * (J⁻¹).val * B.map inc * (K⁻¹).val * V.map inc =
      U'.map inc * (L⁻¹).val * V'.map inc) :
    rankKronR (h := h) (U.map (mapL φ)) * (J'⁻¹).val * rankKronR (h := h) (B.map (mapL φ)) *
      (K'⁻¹).val * rankKronR (h := h) (V.map (mapL φ)) =
      rankKronR (h := h) (U'.map (mapL φ)) * (L'⁻¹).val * rankKronR (h := h) (V'.map (mapL φ)) := by
  let X := affineCascadeUnit J K (B.map inc)
  let X' := affineCascadeTensorUnit J' K' (rankKronR (h := h) (B.map (mapL φ)))
  have hX : X.val = letterPencilLaur (affineCascadeCoeffs C D B) := by
    change fromBlocks J.val (-(B.map inc)) 0 K.val =
      evalDivisionPencil inc (affineCascadeCoeffs C D B) (fun l => MNSeries.C (magnusLetter l))
    rw [evalDivisionPencil_affineCascadeCoeffs]
    change _ = fromBlocks (letterPencilLaur C) (-(B.map inc)) 0 (letterPencilLaur D)
    rw [← hJ, ← hK]
  have hX' : X'.val = letterTensorLaur φ (affineCascadeCoeffs C D B) Y :=
    affineCascadeTensorUnit_val φ Y hY0 C D B J' K' hJ' hK'
  have hg : (fromCols U 0).map inc * (X⁻¹).val * (fromRows 0 V).map inc =
      U'.map inc * (L⁻¹).val * V'.map inc := by
    rw [fromCols_map, fromRows_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
      affineCascade_output]
    exact he
  have ht := laurAffine_outputs_eq_at_tensor φ Y hY0 hY (affineCascadeCoeffs C D B) F
    (fromCols U 0) (fromRows 0 V) U' V' X L hX hL X' L' hX' hL' hg
  rw [fromCols_map, fromRows_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    affineCascadeTensorUnit_output] at ht
  exact ht

end Counting.FixedJoin
