module

public import SchubertCounting.Paper.CountingDeodharPivotFixed
public import SchubertCounting.Paper.CountingResidueTorusPoints
public import SchubertCounting.Paper.CountingPerturbCompareRead

/-! # The insertion-word torus morphism into the affine Richardson stratum -/

@[expose] public section

namespace Counting

open AlgebraicGeometry BruhatIntervals.TypeA FlagVarieties Matrix

noncomputable section

universe u

variable {n : ℕ}

/-- The coordinate ring of the torus with one coordinate for each omission of the insertion word. -/
abbrev DeodharTorusRing (k : Type u) [CommRing k] (a z : Equiv.Perm (Fin n)) :=
  MonoidAlgebra k (Multiplicative (Fin (paramCount a z) → ℤ))

/-- The scheme torus with one coordinate for each omission of the insertion word. -/
def deodharTorusScheme (k : Type u) [CommRing k] (a z : Equiv.Perm (Fin n)) : Scheme :=
  Spec (.of (DeodharTorusRing k a z))

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The parameter tuple of a ring-valued torus point, extended by one past the omissions. -/
def deodharTorusParams (a z : Equiv.Perm (Fin n))
    (f : DeodharTorusRing k a z →ₐ[k] A) : ℕ → A :=
  extendParams (laurentTorusPointsEquiv k A f).val

/-- The torus parameters of a point are units. -/
theorem deodharTorusParams_isUnit (a z : Equiv.Perm (Fin n))
    (f : DeodharTorusRing k a z →ₐ[k] A) (j : ℕ) : IsUnit (deodharTorusParams a z f j) :=
  isUnit_extendParams (laurentTorusPointsEquiv k A f).property j

/-- The torus parameters of a point are its coordinates. -/
theorem deodharTorusParams_apply (a z : Equiv.Perm (Fin n))
    (f : DeodharTorusRing k a z →ₐ[k] A) (j : Fin (paramCount a z)) :
    deodharTorusParams a z f j = (laurentTorusPointsEquiv k A f).val j := by
  simp [deodharTorusParams, extendParams, j.isLt]

/-- The torus parameters commute with algebra homomorphisms. -/
theorem deodharTorusParams_comp {B : Type u} [CommRing B] [Algebra k B]
    (a z : Equiv.Perm (Fin n)) (f : DeodharTorusRing k a z →ₐ[k] A) (g : A →ₐ[k] B) :
    deodharTorusParams a z (g.comp f) = g ∘ deodharTorusParams a z f := by
  funext j
  simp only [deodharTorusParams, extendParams, Function.comp_apply]
  split_ifs
  · rfl
  · exact (map_one g).symm

/-- A torus point gives a point of the Richardson cell whose first flag is the flag of the chart
matrix at its torus parameters. -/
theorem exists_deodharTorusPoint (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (f : DeodharTorusRing k a z →ₐ[k] A) :
    ∃ q : RichardsonCellIndex a z → A, (richardsonCellRelative a z q).IsUpperTriangular ∧
      matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) =
        matrixFlag (chartMatrix a z (deodharTorusParams a z f))
          (Incidence.chartMatrix_det_isUnit hz _) :=
  exists_richardsonCellPoint_of_frame a z _ (Incidence.chartMatrix_det_isUnit hz _)
    (inRichardson_chartMatrix hz (deodharTorusParams_isUnit a z f))

/-- The comorphism induced by the ordered product of insertion-word shears. -/
def deodharTorusComorphism (k : Type u) [CommRing k] (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    RichardsonCellRing k a z →ₐ[k] DeodharTorusRing k a z :=
  let h := exists_deodharTorusPoint a z hz (AlgHom.id k (DeodharTorusRing k a z))
  (richardsonCellAlgebraPoints a z).symm ⟨h.choose, h.choose_spec.1⟩

/-- The torus morphism represents the prescribed matrix flag over every coefficient algebra. -/
theorem deodharTorusComorphism_flag (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (f : DeodharTorusRing k a z →ₐ[k] A) :
    let q := (richardsonCellAlgebraPoints a z (f.comp (deodharTorusComorphism k a z hz))).val
    matrixFlag (richardsonCellFirst a z q) (richardsonCellFirst_det_isUnit a z q) =
      matrixFlag (chartMatrix a z (deodharTorusParams a z f))
          (Incidence.chartMatrix_det_isUnit hz _) := by
  let L := DeodharTorusRing k a z
  let ρ := deodharTorusComorphism k a z hz
  let h := exists_deodharTorusPoint a z hz (AlgHom.id k L)
  let e := richardsonCellAlgebraPoints (k := k) (A := L) a z
  let e' := richardsonCellAlgebraPoints (k := k) (A := A) a z
  have hρ : (e ρ).val = h.choose :=
    congrArg Subtype.val (e.apply_symm_apply ⟨h.choose, h.choose_spec.1⟩)
  have hVal : (e' (f.comp ρ)).val = f ∘ h.choose := by
    funext i
    show f (ρ (richardsonCellCoordinate k a z i)) = f (h.choose i)
    exact congrArg (fun x : L => f x) (congrFun hρ i)
  have hMap := matrixFlag_eq_map_ringHom f.toRingHom _ _ h.choose_spec.2
  have hFirst : (richardsonCellFirst a z h.choose).map f.toRingHom =
      richardsonCellFirst a z (e' (f.comp ρ)).val := by
    rw [richardsonCellFirst_map, hVal]
    rfl
  have hTorus : (chartMatrix a z (deodharTorusParams a z (AlgHom.id k L))).map f.toRingHom =
      chartMatrix a z (deodharTorusParams a z f) := by
    rw [chartMatrix_map_hom]
    change chartMatrix a z (f ∘ deodharTorusParams a z (AlgHom.id k L)) = _
    rw [← deodharTorusParams_comp, AlgHom.comp_id]
  exact (matrixFlag_congr' hFirst).symm.trans (hMap.trans (matrixFlag_congr' hTorus))

/-- The map from the parameter scheme to the affine Richardson stratum. -/
def deodharTorusMorphism (k : Type u) [CommRing k] (a z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    deodharTorusScheme k a z ⟶ richardsonCellScheme k a z :=
  Spec.map (CommRingCat.ofHom (deodharTorusComorphism k a z hz).toRingHom)

end

end Counting
