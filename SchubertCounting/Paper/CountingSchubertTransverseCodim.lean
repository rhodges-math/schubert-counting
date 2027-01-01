module

public import SchubertCounting.Paper.CountingSchubertTransversePair
public import SchubertCounting.FlagVarieties.TypeA.Permutations.AdjacentLength

/-! # Normal coordinates of the complete Schubert cells -/

@[expose] public section

namespace Counting

open Schubert Schubert.Geometry
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K
local notation "End" => Module.End K (CoordinateSpace K n)

private theorem permBlock_inv_mul (w : Equiv.Perm (Fin n)) :
    (permBlock w.symm * permBlock w : Mat) = 1 := by
  rw [permBlock_mul, ← Equiv.Perm.inv_def, inv_mul_cancel, permBlock_one]

private theorem permBlock_mul_inv (w : Equiv.Perm (Fin n)) :
    (permBlock w * permBlock w.symm : Mat) = 1 := by
  rw [permBlock_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permBlock_one]

/-- The permutation matrix of each Bruhat cell index is invertible. -/
theorem conormal_permBlock_isUnit (w : Equiv.Perm (Fin n)) : IsUnit (permBlock w : Mat) :=
  IsUnit.of_mul_eq_one (permBlock w.symm) (permBlock_mul_inv w)

private theorem frame_perm_inverse (G : Mat) (hG : IsUnit G) (w : Equiv.Perm (Fin n)) :
    (G * permBlock w)⁻¹ = permBlock w.symm * G⁻¹ := by
  let P : Mat := permBlock w
  let P' : Mat := permBlock w.symm
  have hmul : (G * P) * (P' * G⁻¹) = 1 := by
    calc
      _ = G * (P * P') * G⁻¹ := by noncomm_ring
      _ = _ := by rw [show P * P' = 1 from permBlock_mul_inv w, Matrix.mul_one,
        Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG)]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hG.mul (conormal_permBlock_isUnit w))
  exact ((Matrix.nonsing_inv_mul_cancel_left (G * P) (P' * G⁻¹) hd).symm.trans
    (by rw [hmul, Matrix.mul_one])).symm

private noncomputable def frameConjugate (G : Mat) : Mat →ₗ[K] Mat :=
  (LinearMap.mulRight K G).comp (LinearMap.mulLeft K G⁻¹)

private theorem frameConjugate_apply (G B : Mat) : frameConjugate G B = G⁻¹ * B * G := rfl

private theorem frameConjugate_cancel (G B : Mat) (hG : IsUnit G) :
    frameConjugate G (G * B * G⁻¹) = B := by
  rw [frameConjugate_apply]
  calc
    _ = (G⁻¹ * G) * B * (G⁻¹ * G) := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG),
      Matrix.one_mul, Matrix.mul_one]

private theorem frameConjugate_cancel' (G B : Mat) (hG : IsUnit G) :
    G * frameConjugate G B * G⁻¹ = B := by
  rw [frameConjugate_apply]
  calc
    _ = (G * G⁻¹) * B * (G * G⁻¹) := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG),
      Matrix.one_mul, Matrix.mul_one]

private theorem permuted_frame_stabilizer (G B : Mat) (hG : IsUnit G)
    (w : Equiv.Perm (Fin n)) :
    Matrix.toLin' B ∈ flagStabilizer
      (conormalFrameFlag (G * permBlock w) (hG.mul (conormal_permBlock_isUnit w))) ↔
      ∀ i j : Fin n, w.symm j < w.symm i → frameConjugate G B i j = 0 := by
  rw [conormal_frame_stabilizer_iff, frame_perm_inverse G hG w]
  have h : (permBlock w.symm * G⁻¹) * B * (G * permBlock w) =
      permBlock w.symm * frameConjugate G B * permBlock w := by
    rw [frameConjugate_apply]
    noncomm_ring
  rw [h]
  constructor
  · intro hb i j hij
    have hz := hb hij
    rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hz
    exact hz
  · intro hb i j hij
    rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_symm]
    apply hb
    simpa only [Equiv.symm_apply_apply, id_eq] using hij

/-- In a frame common to both flags, a normal direction is detected by entries
strictly below the diagonal in both column orders. -/
theorem mem_schubert_stabilizer_sum_iff (G B : Mat) (hG : IsUnit G)
    (w : Equiv.Perm (Fin n)) :
    Matrix.toLin' B ∈ flagStabilizer
      (conormalFrameFlag (G * permBlock w) (hG.mul (conormal_permBlock_isUnit w))) ⊔
      flagStabilizer (conormalFrameFlag G hG) ↔
      ∀ i j : Fin n, j < i → w.symm j < w.symm i → (G⁻¹ * B * G) i j = 0 := by
  change _ ↔ ∀ i j : Fin n, j < i → w.symm j < w.symm i → frameConjugate G B i j = 0
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨X, hX, Y, hY, hXY⟩ i j hij hw
    let U := LinearMap.toMatrix' X
    let V := LinearMap.toMatrix' Y
    have hU : Matrix.toLin' U = X :=
      (Matrix.toLin'_apply' _).trans (LinearMap.mulVecLin_toMatrix' _)
    have hV : Matrix.toLin' V = Y :=
      (Matrix.toLin'_apply' _).trans (LinearMap.mulVecLin_toMatrix' _)
    have he : U + V = B := by
      apply Matrix.toLin'.injective
      rw [map_add, hU, hV, hXY]
    have hu := (permuted_frame_stabilizer G U hG w).mp (by simpa only [hU] using hX) i j hw
    have hv := (conormal_frame_stabilizer_iff G V hG).mp (by simpa only [hV] using hY) hij
    rw [← frameConjugate_apply G V] at hv
    rw [← he, map_add, Matrix.add_apply, hu, hv, add_zero]
  · intro h
    let C := frameConjugate G B
    let U : Mat := fun i j => if i ≤ j then C i j else 0
    let V := C - U
    let X := G * V * G⁻¹
    let Y := G * U * G⁻¹
    refine ⟨Matrix.toLin' X, (permuted_frame_stabilizer G X hG w).mpr ?_,
      Matrix.toLin' Y, (conormal_frame_stabilizer_iff G Y hG).mpr ?_, ?_⟩
    · intro i j hw
      rw [frameConjugate_cancel G V hG]
      change C i j - (if i ≤ j then C i j else 0) = 0
      split_ifs with hle
      · exact sub_self _
      · rw [sub_zero]
        exact h i j (lt_of_not_ge hle) hw
    · rw [← frameConjugate_apply G Y, frameConjugate_cancel G U hG]
      intro i j hij
      exact ite_eq_right (not_le.mpr hij)
    · rw [← map_add]
      congr 1
      calc
        X + Y = G * (V + U) * G⁻¹ := by dsimp only [X, Y]; noncomm_ring
        _ = B := by rw [show V + U = C from sub_add_cancel C U, frameConjugate_cancel' G B hG]

/-- The coordinates of the Schubert normal space in a frame adapted to the pair. -/
abbrev SchubertNormalIndex (w : Equiv.Perm (Fin n)) :=
  ↥(FinPermutation.noninversionSet (w.symm : FinPermutation n))

private theorem mem_normalIndex_iff (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (j, i) ∈ FinPermutation.noninversionSet (w.symm : FinPermutation n) ↔
      j < i ∧ w.symm j < w.symm i := by
  simp [FinPermutation.noninversionSet]

private noncomputable def relativeNormalCoordinates (G : Mat) (w : Equiv.Perm (Fin n)) :
    End →ₗ[K] (SchubertNormalIndex w → K) :=
  LinearMap.pi fun p => (Matrix.entryLinearMap K K p.val.2 p.val.1).comp
    ((frameConjugate G).comp Matrix.toLinAlgEquiv'.symm.toLinearMap)

private theorem relativeNormalCoordinates_apply (G : Mat) (w : Equiv.Perm (Fin n))
    (B : Mat) (q : SchubertNormalIndex w) :
    relativeNormalCoordinates G w (Matrix.toLin' B) q = frameConjugate G B q.val.2 q.val.1 := by
  change frameConjugate G ((Matrix.toLinAlgEquiv' : Mat ≃ₐ[K] End).symm
    (Matrix.toLinAlgEquiv' B)) q.val.2 q.val.1 = _
  rw [AlgEquiv.symm_apply_apply]

private theorem relativeNormalCoordinates_surjective (G : Mat) (hG : IsUnit G)
    (w : Equiv.Perm (Fin n)) : Function.Surjective (relativeNormalCoordinates G w) := by
  intro x
  let B : Mat := fun i j =>
    if h : (j, i) ∈ FinPermutation.noninversionSet (w.symm : FinPermutation n) then
      x ⟨(j, i), h⟩ else 0
  refine ⟨Matrix.toLin' (G * B * G⁻¹), funext fun p => ?_⟩
  rw [relativeNormalCoordinates_apply, frameConjugate_cancel G B hG]
  exact dite_eq_left p.prop

private theorem relativeNormalCoordinates_ker (G : Mat) (hG : IsUnit G)
    (w : Equiv.Perm (Fin n)) :
    LinearMap.ker (relativeNormalCoordinates G w) =
      flagStabilizer (conormalFrameFlag (G * permBlock w)
        (hG.mul (conormal_permBlock_isUnit w))) ⊔ flagStabilizer (conormalFrameFlag G hG) := by
  ext A
  obtain ⟨B, rfl⟩ := Matrix.toLin'.surjective A
  rw [LinearMap.mem_ker, mem_schubert_stabilizer_sum_iff G B hG w]
  change relativeNormalCoordinates G w (Matrix.toLin' B) = 0 ↔
    ∀ i j : Fin n, j < i → w.symm j < w.symm i → frameConjugate G B i j = 0
  constructor
  · intro h i j hij hw
    let q : SchubertNormalIndex w := ⟨(j, i), (mem_normalIndex_iff w i j).mpr ⟨hij, hw⟩⟩
    have he := congrFun h q
    rw [relativeNormalCoordinates_apply] at he
    exact he
  · intro h
    funext q
    rw [relativeNormalCoordinates_apply]
    have hq := (mem_normalIndex_iff w q.val.2 q.val.1).mp q.prop
    exact h _ _ hq.1 hq.2

/-- The Schubert cell normal space has one dimension per noninversion of its relative
permutation. Together with the inversion count this is the dimension of the flag variety. -/
theorem schubert_normal_finrank_add_length (G : Mat) (hG : IsUnit G) (w : Equiv.Perm (Fin n)) :
    Module.finrank K (SchubertNormal (conormalFrameFlag (G * permBlock w)
      (hG.mul (conormal_permBlock_isUnit w))) (conormalFrameFlag G hG)) +
      FinPermutation.length w = FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) := by
  have hdim := ((relativeNormalCoordinates G w).quotKerEquivOfSurjective
    (relativeNormalCoordinates_surjective G hG w)).finrank_eq
  rw [relativeNormalCoordinates_ker G hG w] at hdim
  change Module.finrank K (SchubertNormal (conormalFrameFlag (G * permBlock w)
      (hG.mul (conormal_permBlock_isUnit w))) (conormalFrameFlag G hG)) = _ at hdim
  rw [hdim, Module.finrank_pi, Fintype.card_coe]
  change _ + (FinPermutation.inversionSet w).card =
    (FinPermutation.inversionSet (Fin.revPerm : Equiv.Perm (Fin n))).card
  rw [FinPermutation.inversionSet_revPerm,
    FinPermutation.increasingPairs_card (w.symm : FinPermutation n)]
  have hl := FinPermutation.length_symm w
  change (FinPermutation.inversionSet (w.symm : FinPermutation n)).card =
    (FinPermutation.inversionSet w).card at hl
  rw [hl]
  exact Nat.add_comm _ _

end Counting
