module

public import SchubertCounting.Paper.CountingIncidenceFiberMorphism
public import SchubertCounting.Paper.CountingChartsRecoverMain

/-! # Faithfulness of the incidence fibre map on ring-valued flags -/

@[expose] public section

namespace Counting.Incidence

open AlgebraicGeometry CategoryTheory FlagVarieties Matrix BruhatIntervals.TypeA
open FlagVarieties.Foundations.QuotientCharts
open scoped Matrix

noncomputable section

variable {n : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))

private theorem isUnit_xPart_ring {dx d : ℕ} {q : Fin d → A}
    (hq : ∀ i, IsUnit (q i)) (j : ℕ) : IsUnit (xPart dx q j) := by
  unfold xPart
  split_ifs
  · exact hq _
  · exact isUnit_one

private theorem isUnit_yPart_ring {dx d : ℕ} {q : Fin d → A}
    (hq : ∀ i, IsUnit (q i)) (j : ℕ) : IsUnit (yPart dx q j) := by
  unfold yPart
  split_ifs
  · exact hq _
  · exact isUnit_one

private theorem eq_of_parts_ring {dx d : ℕ} {q q' : Fin d → A}
    (hx : ∀ j, j < dx → xPart dx q j = xPart dx q' j)
    (hy : ∀ j, dx + j < d → yPart dx q j = yPart dx q' j) : q = q' := by
  funext i
  by_cases hi : i.val < dx
  · simpa only [xPart, i.isLt, hi, and_self, dite_true] using hx i.val hi
  · have h1 : dx + (i.val - dx) < d := by omega
    have h := hy (i.val - dx) h1
    simp only [yPart, h1, dite_true] at h
    convert h using 2 <;> exact Fin.ext (by simp only; omega)

private theorem chart_params_eq_ring {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) {x x' : ℕ → A}
    (hx : ∀ i, IsUnit (x i)) (hx' : ∀ i, IsUnit (x' i)) {c : Mat A}
    (hc : InUpperBorel c) (h : chartMatrix a z x' = chartMatrix a z x * c)
    (j : ℕ) (hj : j < paramCount a z) : x' j = x j := by
  obtain ⟨O₁, O₂, hO⟩ := chartMatrix_recover (Q := A) hz j hj
  rw [(hO x' hx' 1 inUpperBorel_one).2, Matrix.mul_one, h, (hO x hx c hc).2]

private theorem upper_change_of_ringFlag {F G : Mat A} (hF : IsUnit F.det) (hG : IsUnit G.det)
    (h : matrixFlag F hF = matrixFlag G hG) : ∃ c, InUpperBorel c ∧ G = F * c := by
  let c := F⁻¹ * G
  have hDet : IsUnit c.det := by
    change IsUnit (F⁻¹ * G).det
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hF).mul hG
  exact ⟨c, upperBorel_of_triangular_isUnit_det ((matrixFlag_eq_iff F G hF hG).mp h) hDet,
    (Matrix.mul_nonsing_inv_cancel_left F G hF).symm⟩

private theorem mono_of_injective_algebraPoints {C : Type} [CommRing C] [Algebra K C]
    {Y : Scheme} (f : Spec (.of C) ⟶ Y) (y : Y ⟶ Spec (.of K))
    (hBase : f ≫ y = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (hInj : ∀ (R : Type) [CommRing R] [Algebra K R],
      Function.Injective (fun φ : C →ₐ[K] R => Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f)) :
    Mono f := by
  have hAffine (R : CommRingCat) (p q : Spec R ⟶ Spec (.of C)) (h : p ≫ f = q ≫ f) : p = q := by
    have hpq : p ≫ Spec.map (CommRingCat.ofHom (algebraMap K C)) =
        q ≫ Spec.map (CommRingCat.ofHom (algebraMap K C)) := by
      simpa only [Category.assoc, hBase] using congrArg (fun g => g ≫ y) h
    let : Algebra K R := affinePointPairAlgebra K p q hpq
    let F := affinePointPairLeftHom K p q hpq
    let G := affinePointPairRightHom K p q hpq
    have hF := affinePointPairLeftHom_spec K p q hpq
    have hG := affinePointPairRightHom_spec K p q hpq
    have hFG : F = G := hInj R (show Spec.map (CommRingCat.ofHom F.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom G.toRingHom) ≫ f by rw [hF, hG, h])
    exact hF.symm.trans ((congrArg (fun φ : C →ₐ[K] R =>
      Spec.map (CommRingCat.ofHom φ.toRingHom)) hFG).trans hG)
  constructor
  intro U p q h
  apply U.affineOpenCover.openCover.hom_ext
  intro i
  apply hAffine (U.affineOpenCover.X i)
  change (U.affineOpenCover.f i ≫ p) ≫ f = (U.affineOpenCover.f i ≫ q) ≫ f
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun g => U.affineOpenCover.f i ≫ g) h

private theorem xPart_map_algHom {C : Type} [CommRing C] [Algebra K C]
    {d : ℕ} (dx : ℕ) (q : Fin d → C) (f : C →ₐ[K] A) :
    (fun j => f (xPart dx q j)) = xPart dx (f ∘ q) := by
  funext i
  simp only [xPart, Function.comp_apply]
  split_ifs <;> simp

private theorem chartMatrix_xPart_flag_baseChange {C : Type} [CommRing C] [Algebra K C]
    {d : ℕ} (a z : Equiv.Perm (Fin n)) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (q : Fin d → C) (f : C →ₐ[K] A) :
    let x := xPart (paramCount a z) q
    let x' := xPart (paramCount a z) (f ∘ q)
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      FlagScheme.ofRingFlag K (matrixFlag (chartMatrix a z x) (chartMatrix_det_isUnit hz x)) =
      FlagScheme.ofRingFlag K (matrixFlag (chartMatrix a z x') (chartMatrix_det_isUnit hz x')) := by
  intro x x'
  let : Algebra C A := f.toRingHom.toAlgebra
  let : IsScalarTower K C A := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  let F := chartMatrix a z x
  let hF := chartMatrix_det_isUnit hz x
  change Spec.map (CommRingCat.ofHom (algebraMap C A)) ≫
      FlagScheme.ofRingFlag K (matrixFlag F hF) = _
  rw [FlagScheme.ofRingFlag_baseChange, matrixFlag_map F hF (isUnit_det_map _ hF)]
  apply congrArg (FlagScheme.ofRingFlag K)
  apply matrixFlag_congr'
  change F.map f.toRingHom = chartMatrix a z x'
  exact (chartMatrix_map_hom f.toRingHom a z x).trans
    (congrArg (chartMatrix a z) (xPart_map_algHom (paramCount a z) q f))

private theorem algebraPoints_injective_of_firstFlags {C : Type} [CommRing C] [Algebra K C]
    {Y : Scheme} (f : Spec (.of C) ⟶ Y) (g : Y ⟶ FlagScheme K n)
    (F : (C →ₐ[K] A) → CoordinateFlag A n) (hF : Function.Injective F)
    (h : ∀ φ : C →ₐ[K] A, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f ≫ g =
      FlagScheme.ofRingFlag K (F φ)) :
    Function.Injective (fun φ : C →ₐ[K] A => Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f) := by
  intro p q hpq
  apply hF
  apply FlagScheme.ofRingFlag_injective (R := K)
  simpa only [Category.assoc, h] using congrArg (fun p' => p' ≫ g) hpq

private def chartIncidenceRingFirstFlag (a a' z : Equiv.Perm (Fin n)) (T : Mat K)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (f : ChartIncidenceAlgebra a a' z T →ₐ[K] A) : CoordinateFlag A n :=
  let q := (chartIncidenceAlgebraPoints (k := K) (S := A) a a' z T f).val
  let x := xPart (paramCount a z) q
  matrixFlag (chartMatrix a z x) (chartMatrix_det_isUnit hz x)

private theorem chartIncidenceRingFirstFlag_injective
    (a a' z : Equiv.Perm (Fin n)) (T : Mat K) (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a') :
    Function.Injective (chartIncidenceRingFirstFlag (K := K) (A := A) a a' z T hz) := by
  intro f g hF
  let p := chartIncidenceAlgebraPoints (k := K) (S := A) a a' z T f
  let q := chartIncidenceAlgebraPoints (k := K) (S := A) a a' z T g
  let x (r : Fin (numParams a a' z) → A) := xPart (paramCount a z) r
  let y (r : Fin (numParams a a' z) → A) := yPart (paramCount a z) r
  let F (r : Fin (numParams a a' z) → A) := chartMatrix a z (x r)
  let G (r : Fin (numParams a a' z) → A) := chartMatrix a' z (y r)
  let T' := T.map (algebraMap K A)
  have hT' : IsLowerTri T' := isLowerTri_map_hom (algebraMap K A) hT
  have hUd : IsUnit T'.det := isUnit_det_map _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  change matrixFlag (F p.val) (chartMatrix_det_isUnit hz (x p.val)) =
    matrixFlag (F q.val) (chartMatrix_det_isUnit hz (x q.val)) at hF
  obtain ⟨c, hc, hFc⟩ := upper_change_of_ringFlag _ _ hF
  obtain ⟨b, hb, hp⟩ := (chartIncidence_forbidden_iff_borel a a' z hz hz' T' hT' hUd p.val).mp
    p.property.2
  obtain ⟨b', hb', hq⟩ := (chartIncidence_forbidden_iff_borel a a' z hz hz' T' hT' hUd q.val).mp
    q.property.2
  change T' * G p.val = F p.val * b at hp
  change T' * G q.val = F q.val * b' at hq
  obtain ⟨bi, hbi, -, hbi'⟩ := hb.exists_inv
  have hFp : F p.val = T' * G p.val * bi := by rw [hp, Matrix.mul_assoc, hbi', Matrix.mul_one]
  have hGc : G q.val = G p.val * (bi * c * b') := by
    have h := calc
      T' * G q.val = F q.val * b' := hq
      _ = T' * (G p.val * (bi * c * b')) := by rw [hFc, hFp]; simp only [Matrix.mul_assoc]
    have h' := congrArg (fun M : Mat A => T'⁻¹ * M) h
    simpa only [Matrix.nonsing_inv_mul_cancel_left T' _ hUd] using h'
  apply (chartIncidenceAlgebraPoints (k := K) (S := A) a a' z T).injective
  apply Subtype.ext
  symm
  apply eq_of_parts_ring (dx := paramCount a z)
  · exact chart_params_eq_ring hz (isUnit_xPart_ring p.property.1)
      (isUnit_xPart_ring q.property.1) hc hFc
  · intro j hj
    exact chart_params_eq_ring hz' (isUnit_yPart_ring p.property.1) (isUnit_yPart_ring q.property.1)
      ((hbi.mul hc).mul hb') hGc j (by unfold numParams at hj; omega)

/-- On an affine point the morphism to the pair scheme has the first chart flag
as its composite with the closed immersion into the flag scheme. -/
theorem chartIncidenceToRichardson_affinePoint
    (u v w : Equiv.Perm (Fin n)) (T : Mat K) (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE (Rev * w) (Rev * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Rev * w) (Rev * v))
    (φ : ChartIncidenceAlgebra (Rev * u) (Rev * v) (Rev * w) T →ₐ[K] A) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chartIncidenceToRichardson u v w T hT hU hz hz' ≫
        (richardsonPairIdeal u v w T hU).subschemeι =
      FlagScheme.ofRingFlag K (matrixFlag (chartMatrix (Rev * u) (Rev * w)
        (xPart (paramCount (Rev * u) (Rev * w))
          (chartIncidenceAlgebraPoints (k := K) (S := A) (Rev * u) (Rev * v) (Rev * w) T φ).val))
        (chartMatrix_det_isUnit hz _)) :=
  let coordinate := chartIncidenceCoordinate (Rev * u) (Rev * v) (Rev * w) T
  let p := (chartIncidenceAlgebraPoints (k := K) (S := A) (Rev * u) (Rev * v) (Rev * w) T φ).val
  let h := chartIncidenceToRichardson_subschemeι u v w T hT hU hz hz'
  let hp : φ ∘ coordinate = p := funext fun i =>
    (chartIncidenceAlgebraPoints_coordinate (Rev * u) (Rev * v) (Rev * w) T φ i).symm
  (congrArg (fun s : Spec (.of (ChartIncidenceAlgebra (Rev * u) (Rev * v) (Rev * w) T)) ⟶
      FlagScheme K n => Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ s) h).trans
    ((chartMatrix_xPart_flag_baseChange (Rev * u) (Rev * w) hz coordinate φ).trans
      (congrArg (fun r =>
        let x := xPart (paramCount (Rev * u) (Rev * w)) r
        FlagScheme.ofRingFlag K (matrixFlag (chartMatrix (Rev * u) (Rev * w) x)
          (chartMatrix_det_isUnit hz x))) hp))

/-- The incidence fibre morphism is a monomorphism. Parameters are recovered
from the two chart frames on arbitrary affine test schemes. -/
theorem chartIncidenceToRichardson_mono
    (u v w : Equiv.Perm (Fin n)) (T : Mat K) (hT : IsLowerTri T) (hU : IsUnit T)
    (hz : (permutationCoxeterSystem n).BruhatLE (Rev * w) (Rev * u))
    (hz' : (permutationCoxeterSystem n).BruhatLE (Rev * w) (Rev * v)) :
    Mono (chartIncidenceToRichardson u v w T hT hU hz hz') :=
  let J := richardsonPairIdeal u v w T hU
  let f := chartIncidenceToRichardson u v w T hT hU hz hz'
  mono_of_injective_algebraPoints f (J.subschemeι ≫ FlagScheme.toSpec K n)
    (chartIncidenceToRichardson_toSpec u v w T hT hU hz hz')
    (fun (R : Type) [CommRing R]
        [Algebra K R] => algebraPoints_injective_of_firstFlags f J.subschemeι
      (chartIncidenceRingFirstFlag (A := R) (Rev * u) (Rev * v) (Rev * w) T hz)
      (chartIncidenceRingFirstFlag_injective (A := R) (Rev * u) (Rev * v) (Rev * w) T hT hU hz hz')
      (chartIncidenceToRichardson_affinePoint (A := R) u v w T hT hU hz hz'))

end

end Counting.Incidence
