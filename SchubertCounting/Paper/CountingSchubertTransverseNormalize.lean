module

public import SchubertCounting.Paper.CountingSchubertTransverseBigCell
public import SchubertCounting.Paper.CountingSchubertTransversePair
public import SchubertCounting.Paper.CountingSchubertTransverseTransport

/-! # Matrix normalization of three reference flags -/

@[expose] public section

namespace Counting

open FlagVarieties SchubertIntersections
open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Idx" => Fin 3 × Fin n × Fin n
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))
local notation "P" => (permBlock Rev)

/-- The scalar frames for the standard, moving and opposite reference flag. -/
def normalizedReferenceMatrices {R : Type*} [CommRing R] (T : Mat R) : Fin 3 → Mat R :=
  ![1, T, P]

/-- A simultaneous coordinate change and independent upper changes of each frame. -/
def normalizedTripleFrames {R : Type*} [CommRing R] (H : Mat R) (B : Fin 3 → Mat R)
    (T : Mat R) (i : Fin 3) : Mat R := H * normalizedReferenceMatrices T i * B i

private theorem reversal_isUnit : IsUnit (P : Mat K) :=
  IsUnit.of_mul_eq_one _ permBlock_rev_mul_self

/-- Each of the normalized reference frames is invertible. -/
theorem normalizedReferenceMatrices_isUnit (T : Mat K) (hT : IsUnit T) (i : Fin 3) :
    IsUnit (normalizedReferenceMatrices T i) := by
  fin_cases i
  · exact isUnit_one
  · exact hT
  · exact reversal_isUnit

/-- The normalized frames give the reference flags of the Richardson pair. -/
theorem normalizedReferenceMatrices_flag (T : Mat K) (hT : IsUnit T) (i : Fin 3) :
    conormalFrameFlag (normalizedReferenceMatrices T i)
      (normalizedReferenceMatrices_isUnit T hT i) = pairReferenceFlags T hT i := by
  fin_cases i <;> rfl

private noncomputable def universalFrame (K : Type*) [CommRing K] (i : Fin 3) :
    Mat (MvPolynomial Idx K) := fun r c => MvPolynomial.X (i, r, c)

private noncomputable def relativeChartMinor (K : Type*) [CommRing K]
    (i j : Fin 3) (s : Fin (n + 1)) : MvPolynomial Idx K :=
  (bigCellBlock Rev s.val ((universalFrame K i).adjugate * universalFrame K j)).det

private theorem aeval_relativeChartMinor (G : Fin 3 → Mat K) (i j : Fin 3) (s : Fin (n + 1)) :
    MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) (relativeChartMinor K i j s) =
      (bigCellBlock Rev s.val ((G i).adjugate * G j)).det := by
  let f : MvPolynomial Idx K →ₐ[K] K :=
    MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2)
  have hmap (i : Fin 3) : (universalFrame K i).map f.toRingHom = G i := by
    ext r c
    exact MvPolynomial.aeval_X (fun p : Idx => G p.1 p.2.1 p.2.2) (i, r, c)
  change f ((bigCellBlock Rev s.val ((universalFrame K i).adjugate * universalFrame K j)).det) = _
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  change ((bigCellBlock Rev s.val ((universalFrame K i).adjugate * universalFrame K j)).map
    f.toRingHom).det = _
  have hadj : (universalFrame K i).adjugate.map f.toRingHom =
      ((universalFrame K i).map f.toRingHom).adjugate :=
    RingHom.map_adjugate f.toRingHom (universalFrame K i)
  rw [bigCellBlock_map, Matrix.map_mul, hadj, hmap, hmap]

private theorem relativeChartMinor_ne_zero (i j : Fin 3) (hij : i ≠ j) (s : Fin (n + 1)) :
    relativeChartMinor K i j s ≠ 0 := by
  classical
  let A : Mat K := cellMatrix Rev (fun _ => 0)
  let G (l : Fin 3) : Mat K := if l = j then A else 1
  have hGi : G i = 1 := by simp [G, hij]
  have hGj : G j = A := by simp [G]
  have hA : IsUnit (bigCellBlock Rev s.val A).det :=
    (inBigCell_matrixFlag_iff Rev A (cellMatrix_isUnit_det Rev _)).mp
      (cellFlag_inBigCell Rev _) s
  intro hzero
  have h := congrArg (MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2)) hzero
  rw [aeval_relativeChartMinor, hGi, hGj, Matrix.adjugate_one, Matrix.one_mul, map_zero] at h
  exact hA.ne_zero h

private theorem bigCellBlock_smul (c : K) (j : ℕ) (A : Mat K) :
    bigCellBlock Rev j (c • A) =
      bigCellBlock Rev j A * Matrix.diagonal (fun k => if k.val < j then c else 1) := by
  ext r k
  rw [Matrix.mul_diagonal]
  by_cases hk : k.val < j <;>
    simp [bigCellBlock, hk, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem relative_in_bigCell (G H : Mat K) (hG : IsUnit G) (hH : IsUnit H)
    (h : ∀ s : Fin (n + 1), (bigCellBlock Rev s.val (G.adjugate * H)).det ≠ 0) :
    InBigCell Rev (matrixFlag (G⁻¹ * H) ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH))) := by
  apply (inBigCell_matrixFlag_iff _ _ _).mpr
  intro s
  apply isUnit_iff_ne_zero.mpr
  have hscalar : G.det • (G⁻¹ * H) = G.adjugate * H := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero, one_smul]
  have hp := h s
  rw [← hscalar, bigCellBlock_smul, Matrix.det_mul] at hp
  exact (mul_ne_zero_iff.mp hp).1

private theorem relative_rev_factor (G H : Mat K) (hG : IsUnit G) (hH : IsUnit H)
    (h : InBigCell Rev (matrixFlag (G⁻¹ * H) ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH)))) :
    ∃ U B : Mat K, U.IsUpperTriangular ∧ B.IsUpperTriangular ∧
      IsUnit U ∧ IsUnit B ∧ H = G * U * P * B := by
  obtain ⟨x, hx⟩ := exists_cellFlag_revPerm_of_inBigCell h
  let M := cellMatrix Rev x
  let U := cellUpper Rev x
  let B := M⁻¹ * (G⁻¹ * H)
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (cellMatrix_isUnit_det Rev x)
  have hB : IsUnit B :=
    (Matrix.isUnit_nonsing_inv_iff.mpr hM).mul ((Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH)
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (cellUpper_isUpperTriangular Rev x)]
    exact Finset.prod_eq_one fun k _ => cellUpper_diag Rev x k
  have hupper : B.IsUpperTriangular := (matrixFlag_eq_iff M (G⁻¹ * H)
    (cellMatrix_isUnit_det Rev x) _).mp hx
  have hM' : M = U * P := by
    change cellMatrix Rev x = U * P
    rw [cellMatrix_eq_upper_perm]; rfl
  have hxB : M * B = G⁻¹ * H := Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  refine ⟨U, B, cellUpper_isUpperTriangular Rev x, hupper,
    (Matrix.isUnit_iff_isUnit_det _).mpr (hUdet ▸ isUnit_one), hB, ?_⟩
  calc
    H = G * (G⁻¹ * H) := (Matrix.mul_nonsing_inv_cancel_left _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hG)).symm
    _ = G * U * P * B := by rw [← hxB, hM']; simp only [Matrix.mul_assoc]

/-- Every nonempty polynomial open in triples of invertible frames contains a triple
with the first and third flags opposite and with the second flag expressed by a
lower triangular matrix in the normalized coordinates. -/
theorem exists_normalized_frame_in_open [Infinite K] (q : MvPolynomial Idx K) (hq : q ≠ 0) :
    ∃ (H : Mat K) (B : Fin 3 → Mat K) (T : Mat K), IsUnit H ∧
      (∀ i, IsUnit (B i) ∧ (B i).IsUpperTriangular) ∧ IsUnit T ∧ IsLowerTri T ∧
      MvPolynomial.aeval
        (fun p : Idx => normalizedTripleFrames H B T p.1 p.2.1 p.2.2) q ≠ 0 := by
  classical
  let d (i j : Fin 3) := ∏ s : Fin (n + 1), relativeChartMinor K i j s
  have hd (i j : Fin 3) (hij : i ≠ j) : d i j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => relativeChartMinor_ne_zero i j hij s
  obtain ⟨G, hG, hq'⟩ := exists_invertible_frame_aeval (q * d 0 2 * d 2 1)
    (mul_ne_zero (mul_ne_zero hq (hd 0 2 (by decide))) (hd 2 1 (by decide)))
  simp only [map_mul] at hq'
  have hrel (i j : Fin 3) (hj : MvPolynomial.aeval (fun p : Idx => G p.1 p.2.1 p.2.2) (d i j) ≠ 0) :
      ∀ s : Fin (n + 1), (bigCellBlock Rev s.val ((G i).adjugate * G j)).det ≠ 0 := by
    simp only [d, map_prod, aeval_relativeChartMinor] at hj
    exact fun s => Finset.prod_ne_zero_iff.mp hj s (Finset.mem_univ _)
  obtain ⟨U₁, B₂, hU₁, hB₂, hu₁, hb₂, e₂⟩ := relative_rev_factor (G 0) (G 2) (hG 0) (hG 2)
    (relative_in_bigCell _ _ (hG 0) (hG 2)
      (hrel 0 2 (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hq').1).2))
  obtain ⟨U₂, B₁, hU₂, hB₁, hu₂, hb₁, e₁⟩ := relative_rev_factor (G 2) (G 1) (hG 2) (hG 1)
    (relative_in_bigCell _ _ (hG 2) (hG 1) (hrel 2 1 (mul_ne_zero_iff.mp hq').2))
  let H := G 0 * U₁
  let B : Fin 3 → Mat K := ![U₁⁻¹, B₁, B₂]
  let T : Mat K := P * (B₂ * U₂) * P
  let : Invertible U₁ := hu₁.invertible
  refine ⟨H, B, T, (hG 0).mul hu₁, fun i => ?_,
    (reversal_isUnit.mul (hb₂.mul hu₂)).mul reversal_isUnit,
    isLowerTri_rev_conj_upper (hB₂.mul hU₂), ?_⟩
  · fin_cases i
    · exact ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu₁,
        Matrix.blockTriangular_inv_of_blockTriangular hU₁⟩
    · exact ⟨hb₁, hB₁⟩
    · exact ⟨hb₂, hB₂⟩
  · have hfac (i : Fin 3) : normalizedTripleFrames H B T i = G i := by
      fin_cases i
      · change G 0 * U₁ * 1 * U₁⁻¹ = G 0
        rw [Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_right U₁ _
          ((Matrix.isUnit_iff_isUnit_det _).mp hu₁)]
      · change (G 0 * U₁) * (P * (B₂ * U₂) * P) * B₁ = G 1
        rw [e₁, e₂]
        noncomm_ring
      · exact e₂.symm
    have h := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hq').1).1
    simpa only [hfac] using h

end Counting
