module

public import SchubertCounting.Paper.CountingConormalMotion

/-! # Polynomial equations for the conormal locus of invertible frames -/

@[expose] public section

namespace Counting

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations
open scoped Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The homogeneous conormal equations in the cotangent coordinates of a tuple of frames. -/
structure FrameConormal (G ξ : ι → Mat R) : Prop where
  lowering : ∀ (a : ι) (i j : Fin n), j ≤ i → ((ξ a)ᵀ * G a) i j = 0
  balanced : (∑ a, G a * (ξ a)ᵀ) = 0
  products : ∀ w : List ι, w.length = n → (w.map fun a => G a * (ξ a)ᵀ).prod = 0

/-- The conormal equations hold over a subring exactly when they hold after
an injective change of coefficient rings. -/
theorem frameConormal_map_iff (f : R →+* S) (hf : Function.Injective f) (G ξ : ι → Mat R) :
    FrameConormal (fun a => f.mapMatrix (G a)) (fun a => f.mapMatrix (ξ a)) ↔
      FrameConormal G ξ := by
  classical
  let m : Mat R →+* Mat S := f.mapMatrix
  have hm : Function.Injective m := Matrix.map_injective hf
  have hpair (A B : Mat R) : m A * (m B)ᵀ = m (A * Bᵀ) := (map_mul m A Bᵀ).symm
  have hlow (a : ι) (i j : Fin n) :
      ((m (ξ a))ᵀ * m (G a)) i j = f (((ξ a)ᵀ * G a) i j) := by
    change (m ((ξ a)ᵀ) * m (G a)) i j = m ((ξ a)ᵀ * G a) i j
    rw [map_mul]
  have hsum : (∑ a, m (G a) * (m (ξ a))ᵀ) = m (∑ a, G a * (ξ a)ᵀ) := by
    rw [map_sum]
    simp only [hpair]
  have hprod (w : List ι) :
      (w.map fun a => m (G a) * (m (ξ a))ᵀ).prod = m (w.map fun a => G a * (ξ a)ᵀ).prod := by
    rw [map_list_prod, List.map_map]
    simp only [hpair]
    rfl
  constructor
  · intro h
    refine ⟨fun a i j hij => hf ?_, hm ?_, fun w hw => hm ?_⟩
    · rw [map_zero, ← hlow]
      exact h.lowering a i j hij
    · rw [map_zero, ← hsum]
      exact h.balanced
    · rw [map_zero, ← hprod]
      exact h.products w hw
  · intro h
    change FrameConormal (fun a => m (G a)) (fun a => m (ξ a))
    refine ⟨fun a i j hij => ?_, ?_, fun w hw => ?_⟩
    · rw [hlow, h.lowering a i j hij, map_zero]
    · rw [hsum, h.balanced, map_zero]
    · rw [hprod, h.products w hw, map_zero]

private theorem list_prod_smul (c : R) (l : List (Mat R)) :
    (l.map fun A => c • A).prod = c ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pow_succ]

/-- The locus is invariant under simultaneous scaling of the covectors. -/
theorem FrameConormal.smul {G ξ : ι → Mat R} (h : FrameConormal G ξ) (c : R) :
    FrameConormal G (fun a => c • ξ a) := by
  have hpair (a : ι) : G a * (c • ξ a)ᵀ = c • (G a * (ξ a)ᵀ) := by
    rw [Matrix.transpose_smul, Matrix.mul_smul]
  refine ⟨fun a i j hij => ?_, ?_, fun w hw => ?_⟩
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_apply, h.lowering a i j hij, smul_zero]
  · simp only [hpair]
    rw [← Finset.smul_sum, h.balanced, smul_zero]
  · simp only [hpair]
    have hs := list_prod_smul c (w.map fun a => G a * (ξ a)ᵀ)
    rw [List.map_map, List.length_map, h.products w hw, smul_zero] at hs
    exact hs

section Field

variable {L : Type*} [Field L]
local notation "V" => CoordinateSpace L n
local notation "End" => Module.End L V

/-- The polynomial matrix expressions of the conormal condition in the column flag. -/
theorem lowersFlag_conormalFrame_iff (G ξ : Mat L) (hG : IsUnit G) :
    LowersFlag (Matrix.toLin' (G * ξᵀ)) (conormalFrameFlag G hG) ↔
      ∀ i j : Fin n, j ≤ i → (ξᵀ * G) i j = 0 := by
  let e := G.toLinearEquiv' hG.invertible
  let b := (Pi.basisFun L (Fin n)).map e
  have hb (j : Fin (n + 1)) : b.flag j = (conormalFrameFlag G hG).step j := by
    dsimp only [b, e]
    rw [conormalFrameFlag, RingFlag.toFieldFlag_step, FlagVarieties.matrixFlag_step,
      Module.Basis.flag_map, Matrix.toLinearEquiv'_apply]
    rfl
  have hm : LinearMap.toMatrix b b (Matrix.toLin' (G * ξᵀ)) = ξᵀ * G := by
    dsimp only [b, e]
    rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right,
      Matrix.toLinearEquiv'_apply, Matrix.toLinearEquiv'_symm_apply,
      Matrix.invOf_eq_nonsing_inv, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
      ← Matrix.mulVecLin_mul, LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
      Matrix.mul_assoc G,
      Matrix.nonsing_inv_mul_cancel_left G _ ((Matrix.isUnit_iff_isUnit_det G).mp hG)]
  rw [lowersFlag_basis_iff b hb, hm]

/-- The polynomial conormal equations agree with the linear endomorphism formulation. -/
theorem frameConormal_iff (G ξ : ι → Mat L) (hG : ∀ a, IsUnit (G a)) :
    FrameConormal G ξ ↔
      (∀ a, LowersFlag (Matrix.toLin' (G a * (ξ a)ᵀ)) (conormalFrameFlag (G a) (hG a))) ∧
        (∑ a, Matrix.toLin' (G a * (ξ a)ᵀ)) = 0 ∧
        ∀ w : List ι, w.length = n → (w.map fun a => Matrix.toLin' (G a * (ξ a)ᵀ)).prod = 0 := by
  let e : Mat L ≃ₐ[L] End := Matrix.toLinAlgEquiv'
  have hsum : (∑ a, Matrix.toLin' (G a * (ξ a)ᵀ)) = 0 ↔ (∑ a, G a * (ξ a)ᵀ) = 0 := by
    change (∑ a, e (G a * (ξ a)ᵀ)) = 0 ↔ _
    rw [← map_sum, ← map_zero e]
    exact e.injective.eq_iff
  have hprod (w : List ι) :
      (w.map fun a => Matrix.toLin' (G a * (ξ a)ᵀ)).prod = 0 ↔
        (w.map fun a => G a * (ξ a)ᵀ).prod = 0 := by
    change (w.map fun a => e (G a * (ξ a)ᵀ)).prod = 0 ↔ _
    have h := map_list_prod e (w.map fun a => G a * (ξ a)ᵀ)
    rw [List.map_map] at h
    rw [← show e (w.map fun a => G a * (ξ a)ᵀ).prod =
      (w.map fun a => e (G a * (ξ a)ᵀ)).prod from h, ← map_zero e]
    exact e.injective.eq_iff
  constructor
  · intro h
    exact ⟨fun a => (lowersFlag_conormalFrame_iff (G a) (ξ a) (hG a)).mpr (h.lowering a),
      hsum.mpr h.balanced, fun w hw => (hprod w).mpr (h.products w hw)⟩
  · rintro ⟨hE, hs, hw⟩
    exact ⟨fun a => (lowersFlag_conormalFrame_iff (G a) (ξ a) (hG a)).mp (hE a),
      hsum.mp hs, fun w hlen => (hprod w).mp (hw w hlen)⟩

end Field

end Counting
