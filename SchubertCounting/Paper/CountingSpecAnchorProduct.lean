module

public import SchubertCounting.Paper.CountingSpecAnchorLimit

/-! # Specializing `P P_𝒜⁻¹`

(5.20) and (5.21) in the proof of Lemma 5.15. Once `Inc_𝒜(q)` is invertible over `K_sp(q)`, the
entries of `P P_𝒜⁻¹` lie in `𝒪_sp` (Cramer's rule, with denominator `det P_𝒜`), and
`sp(P P_𝒜⁻¹) = Inc^(q) ⊗ Id_r`.

* `polySpec f`: `f ∈ 𝕀[q]` as an element of `𝒪_sp`.
* `specialized_anchor_product`: **(5.20)**.
* `anchor_specialized_min`: **(5.21)**.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset Filter GaussSeries BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

variable {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {Ksp : Type*} [Field Ksp] {φ : 𝕀 →+* Ksp} {σ : Type*}

variable (K φ) in
/-- A polynomial `f ∈ 𝕀[q]` as the element `f/1` of `𝒪_sp`. -/
def polySpec (f : MvPolynomial σ 𝕀) : specRing K φ σ :=
  ⟨genFrac K σ f, f, 1, by simp, by simp⟩

/-- `sp(f/1) = f̄`. -/
theorem specMap_polySpec (f : MvPolynomial σ 𝕀) :
    specMap K φ σ (polySpec K φ f) = spFrac φ σ f := by
  rw [specMap_eq (f₁ := f) (f₂ := 1) (by simp) (by simp [polySpec]), map_one, div_one]

/-- Cramer's rule for `M B⁻¹` after a ring homomorphism into a field. -/
theorem map_mul_inv_apply {R F ρ κ : Type*} [CommRing R] [Field F] [Fintype κ] [DecidableEq κ]
    (g : R →+* F) (M : Matrix ρ κ R) (B : Matrix κ κ R) (x : ρ) (y : κ) :
    (M.map g * (B.map g)⁻¹) x y = g ((M * B.adjugate) x y) / g B.det := by
  have hd : (B.map g).det = g B.det := (g.map_det B).symm
  have ha : (B.map g).adjugate = B.adjugate.map g := (g.map_adjugate B).symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv', hd, ha, Matrix.mul_smul, Matrix.smul_apply,
    ← Matrix.map_mul, Matrix.map_apply, smul_eq_mul, div_eq_inv_mul]

private theorem kronecker_one_map {R S ρ κ : Type*} [CommRing R] [CommRing S] {r : ℕ}
    (f : R →+* S) (X : Matrix ρ κ R) :
    (X ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = X.map f ⊗ₖ (1 : Matrix (Fin r) (Fin r) S) := by
  ext x y
  simp only [Matrix.map_apply, kroneckerMap_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {r : ℕ}

local notation "σ" => Fin (numParams a a' z)

private theorem incFrac_eq : incFrac Ksp a a' z = (incPoly Ksp a a' z).map (algebraMap _ _) := by
  ext
  rfl

/-- **(5.20).** If `Inc_𝒜(q)` is invertible over `K_sp(q)`, the entries of `P P_𝒜⁻¹` lie in
`𝒪_sp` and `sp(P P_𝒜⁻¹) = P̄ P̄_𝒜⁻¹ = (Inc(q) Inc_𝒜(q)⁻¹) ⊗ Id_r = Inc^(q) ⊗ Id_r`. -/
theorem specialized_anchor_product (L : Label n (numParams a a' z))
    (P : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (MvPolynomial σ 𝕀))
    (hP : P.map (MvPolynomial.map φ) = incPoly Ksp a a' z ⊗ₖ 1)
    (hPA : (blockRows (P.map (genFrac K σ)) (anchorRows z L)).det ≠ 0)
    (hInc : ((incPoly Ksp a a' z).submatrix (anchorRows z L) id).det ≠ 0) :
    ∃ Qs : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (specRing K φ σ),
      (∀ x y, (Qs x y : FractionRing (MvPolynomial σ K)) =
        (P.map (genFrac K σ) * (blockRows (P.map (genFrac K σ)) (anchorRows z L))⁻¹) x y) ∧
      Qs.map (specMap K φ σ) = hatInc Ksp a a' z L ⊗ₖ 1 := by
  classical
  let A := anchorRows z L
  let g := genFrac (𝕀 := 𝕀) K σ
  let Pp := blockRows P A
  have hD : MvPolynomial.map φ Pp.det ≠ 0 := by
    rw [map_det_blockRows P hP]
    exact pow_ne_zero _ hInc
  have hmem (x : LowerPos n × Fin r) (y : AllowedPos z × Fin r) :
      (P.map g * (blockRows (P.map g) A)⁻¹) x y ∈ specRing K φ σ :=
    ⟨(P * Pp.adjugate) x y, Pp.det, hD, map_mul_inv_apply g P Pp x y⟩
  let Qs : Matrix (LowerPos n × Fin r) (AllowedPos z × Fin r) (specRing K φ σ) :=
    fun x y => ⟨_, hmem x y⟩
  refine ⟨Qs, fun _ _ => rfl, ?_⟩
  let ι := (specRing K φ σ).subtype
  have hQP : Qs * Pp.map (polySpec K φ) = P.map (polySpec K φ) := by
    apply Matrix.map_injective (f := ι) Subtype.val_injective
    change (Qs * Pp.map (polySpec K φ)).map ι = (P.map (polySpec K φ)).map ι
    rw [Matrix.map_mul]
    change (P.map g * (blockRows (P.map g) A)⁻¹) * blockRows (P.map g) A = P.map g
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPA), Matrix.mul_one]
  have hsp := congrArg (Matrix.map · (specMap K φ σ)) hQP
  simp only [Matrix.map_mul] at hsp
  have hspA : (Pp.map (polySpec K φ)).map (specMap K φ σ) =
      (incFrac Ksp a a' z).submatrix A id ⊗ₖ 1 := by
    have h1 : (Pp.map (polySpec K φ)).map (specMap K φ σ) =
        (blockRows (P.map (MvPolynomial.map φ)) A).map (algebraMap _ _) := by
      ext x y
      simp only [Matrix.map_apply, specMap_polySpec, spFrac, RingHom.comp_apply]
      rfl
    rw [h1, hP, incidence_blockRows, kronecker_one_map, incFrac_eq]
    rfl
  have hspP : (P.map (polySpec K φ)).map (specMap K φ σ) = incFrac Ksp a a' z ⊗ₖ 1 := by
    have h1 : (P.map (polySpec K φ)).map (specMap K φ σ) =
        (P.map (MvPolynomial.map φ)).map (algebraMap _ _) := by
      ext x y
      simp only [Matrix.map_apply, specMap_polySpec, spFrac, RingHom.comp_apply]
    rw [h1, hP, kronecker_one_map, incFrac_eq]
  rw [hspA, hspP] at hsp
  have hIA : IsUnit ((incFrac Ksp a a' z).submatrix A id ⊗ₖ
      (1 : Matrix (Fin r) (Fin r) (FractionRing (MvPolynomial σ Ksp)))).det := by
    rw [det_kronecker, det_one, one_pow, mul_one, isUnit_iff_ne_zero]
    refine pow_ne_zero _ ?_
    rw [incFrac_eq, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hInc
  let IA := (incFrac Ksp a a' z).submatrix A id ⊗ₖ
      (1 : Matrix (Fin r) (Fin r) (FractionRing (MvPolynomial σ Ksp)))
  calc Qs.map (specMap K φ σ)
      = Qs.map (specMap K φ σ) * IA * IA⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hIA, Matrix.mul_one]
    _ = hatInc Ksp a a' z L ⊗ₖ 1 := by
        rw [hsp, inv_kronecker, inv_one, ← mul_kronecker_mul, Matrix.mul_one]
        rfl

end

end Counting.Spec
