module

public import SchubertCounting.Paper.CountingConormalAmbient
public import SchubertCounting.FlagVarieties.Foundations.Schemes.AffinePointAlgebraHom

/-! # The ambient chart morphisms represent the flags and cotangent endomorphisms -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open FlagVarieties FlagVarieties.Foundations.QuotientCharts MvPolynomial Matrix

noncomputable section

universe u
variable (k : Type u) [CommRing k] {ι : Type u} [Fintype ι] {n : ℕ}
local notation "Idx" => ConormalChartIndex ι n
local notation "P" => MvPolynomial Idx k
local notation "EndPol" => MvPolynomial (ι × Fin n × Fin n) k

private theorem pivotProductIso_hom_proj (w : ι → Equiv.Perm (Fin n)) (j : Option ι) :
    (conormalAmbientPivotProductIso k w).hom ≫
      Pi.π (affineSpaceOverFamily k (conormalAmbientPivotVars ι n)) j =
      affineOverSpecMap k
          ((conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp (rename (Sigma.mk j))) := by
  let e := conormalAmbientPivotCoordinateEquiv k w
  change (affineOverSpecMap k e.toAlgHom ≫ (affineSpaceOverProductIso k _).hom) ≫ _ = _
  rw [Category.assoc, affineSpaceOverProductIso_hom_π, affineSpaceOverProjection]
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

omit [Fintype ι] in
private theorem conormalPivotCoordinate_apply (w : ι → Equiv.Perm (Fin n)) (j : Option ι)
    (p : conormalAmbientPivotVars ι n j) :
    conormalAmbientPivotCoordinateEquiv k w (rename (Sigma.mk j) (MvPolynomial.X p)) =
      conormalStandardToFrame (k := k) w
          (MvPolynomial.X (conormalAmbientPivotVarsEquiv ⟨j, p⟩)) := by
  rw [rename_X]
  change conormalStandardToFrame w (rename conormalAmbientPivotVarsEquiv (MvPolynomial.X ⟨j, p⟩)) =
      _
  rw [rename_X]

private theorem affineOverSpecMap_comp' {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    affineOverSpecMap k g ≫ affineOverSpecMap k f = affineOverSpecMap k (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

private theorem conormalAmbientPivot_proj (w : ι → Equiv.Perm (Fin n)) (j : Option ι) :
    conormalAmbientPivot k w ≫ conormalAmbientProjection k j =
      affineOverSpecMap k
        ((conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp (rename (Sigma.mk j))) ≫
        conormalAmbientPivotFactor k w j := by
  rw [conormalAmbientPivot, conormalAmbientProjection, Category.assoc, Limits.Pi.map_π,
    ← Category.assoc, pivotProductIso_hom_proj]

private theorem conormalAmbientPivot_some (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    conormalAmbientPivot k w ≫ conormalAmbientProjection k (Option.some a) =
      affineOverSpecMap k (rename (fun i : FlagChartIndex n => (Sum.inl (a, i) : Idx))) ≫
        flagPolynomialPivotOver k (w a) := by
  rw [conormalAmbientPivot_proj]
  change affineOverSpecMap k
    ((conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp (rename (Sigma.mk (Option.some a)))) ≫
    affineOverSpecMap k (renameEquiv k Equiv.ulift.symm).toAlgHom ≫
        flagPolynomialPivotOver k (w a) = _
  let f : MvPolynomial (FlagChartIndex n) k →ₐ[k] MvPolynomial
      (conormalAmbientPivotVars ι n (Option.some a)) k :=
    (renameEquiv k Equiv.ulift.symm).toAlgHom
  let g : MvPolynomial (conormalAmbientPivotVars ι n (Option.some a)) k →ₐ[k] P :=
    (conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp (rename (Sigma.mk (Option.some a)))
  have h : g.comp f = rename (fun p : FlagChartIndex n => (Sum.inl (a, p) : Idx)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change conormalAmbientPivotCoordinateEquiv k w
      (rename (Sigma.mk (Option.some a)) (rename (fun i : FlagChartIndex n => ULift.up i) (X i))) =
        rename (fun p : FlagChartIndex n => (Sum.inl (a, p) : Idx)) (X i)
    rw [rename_X, conormalPivotCoordinate_apply k w (Option.some a) (ULift.up i), rename_X]
    exact conormalStandardToFrame_variable w (.inl (a, i))
  change affineOverSpecMap k g ≫ affineOverSpecMap k f ≫ flagPolynomialPivotOver k (w a) = _
  rw [← Category.assoc, affineOverSpecMap_comp' k f g, h]

/-- The morphism to the affine scheme of standard-basis matrix entries. -/
def conormalEndomorphismCoordinates (w : ι → Equiv.Perm (Fin n)) : EndPol →ₐ[k] P :=
  MvPolynomial.aeval fun p => conormalChartMatrix w MvPolynomial.X p.1 p.2.1 p.2.2

omit [Fintype ι] in
private theorem conormalEndomorphismCoordinates_apply (w : ι → Equiv.Perm (Fin n))
    (p : ι × Fin n × Fin n) :
    conormalEndomorphismCoordinates k w (MvPolynomial.X p) =
      conormalChartMatrix w (MvPolynomial.X (R := k)) p.1 p.2.1 p.2.2 :=
  MvPolynomial.aeval_X (fun p : ι × Fin n × Fin n =>
    conormalChartMatrix w (MvPolynomial.X (R := k)) p.1 p.2.1 p.2.2) p

private def conormalEndVar (p : ι × Fin n × Fin n) :
    Σ j : Option ι, conormalAmbientPivotVars ι n j :=
  ⟨none, p⟩

omit [Fintype ι] in
private theorem conormalAmbientNone_pullback (w : ι → Equiv.Perm (Fin n)) :
    let r : EndPol →ₐ[k] MvPolynomial (Σ j : Option ι, conormalAmbientPivotVars ι n j) k :=
      rename conormalEndVar
    (conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp r =
        conormalEndomorphismCoordinates k w := by
  change (conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp (rename conormalEndVar) = _
  apply MvPolynomial.algHom_ext
  intro i
  change conormalAmbientPivotCoordinateEquiv k w (rename (Sigma.mk (none : Option ι)) (X i)) =
    (conormalEndomorphismCoordinates k w) (X i)
  rw [conormalPivotCoordinate_apply k w none i, conormalStandardToFrame_variable,
    conormalEndomorphismCoordinates_apply k w i]
  rfl

/-- On a product pivot chart, the matrix projection is given by the endomorphism coordinates. -/
theorem conormalAmbientPivot_none (w : ι → Equiv.Perm (Fin n)) :
    conormalAmbientPivot k w ≫ conormalAmbientProjection k none =
      affineOverSpecMap k (conormalEndomorphismCoordinates k w) := by
  rw [conormalAmbientPivot_proj]
  let g : EndPol →ₐ[k] P :=
      (conormalAmbientPivotCoordinateEquiv k w).toAlgHom.comp (rename conormalEndVar)
  change affineOverSpecMap k g ≫ 𝟙 _ = _
  have hg : g = conormalEndomorphismCoordinates k w := conormalAmbientNone_pullback k w
  rw [Category.comp_id, hg]

omit [Fintype ι] in
private theorem flagPivot_polynomial_map_frame (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    (bigCellUniversalMatrix k (w a)).map
      ((rename (fun i : FlagChartIndex n => (Sum.inl (a, i) : Idx))).comp
        (bigCellPivotPolynomialEquiv k (w a)).toAlgHom) =
      conormalChartFrame w (MvPolynomial.X (R := k)) a := by
  let Q := MvPolynomial (FlagChartIndex n) k
  let z : ConormalChartIndex Unit n → Q := Sum.elim (fun p => MvPolynomial.X p.2) (fun _ => 0)
  let V := conormalChartUnipotent z ()
  let hV := conormalChartUnipotent_lower z ()
  let hP := inBigCell_matrixFlag_perm_mul (w a) hV
  have hMap :
      (bigCellUniversalMatrix k (w a)).map (bigCellPivotPolynomialEquiv k (w a)).toAlgHom =
      conormalChartFrame (fun _ : Unit => w a) z () := by
    change (bigCellUniversalMatrix k (w a)).map (bigCellPoint k hP) = _
    exact (map_bigCellPoint (w a) hP).trans (bigCellMatrix_eq_of_perm_mul hP hV rfl)
  let r : Q →ₐ[k] P := rename (fun i : FlagChartIndex n => (Sum.inl (a, i) : Idx))
  rw [← map_map_algHom, hMap]
  ext i j
  obtain ⟨i, rfl⟩ := (w a).surjective i
  rw [Matrix.map_apply, conormalChartFrame_apply, conormalChartFrame_apply]
  simp only [conormalChartUnipotent, Matrix.of_apply]
  split_ifs <;> simp [z, rename_X]

/-- The reference flag projections of the ambient pivot morphism. -/
theorem conormalAmbientPivot_flagProjection (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    (conormalAmbientPivot k w).left ≫ (conormalAmbientProjection k (Option.some a)).left =
      FlagScheme.ofRingFlag k (conormalChartFlag w MvPolynomial.X a) := by
  have h := congrArg Over.Hom.left (conormalAmbientPivot_some k w a)
  rw [show (conormalAmbientPivot k w).left ≫ (conormalAmbientProjection k (Option.some a)).left =
      Spec.map (CommRingCat.ofHom
        (rename (fun i : FlagChartIndex n => (Sum.inl (a, i) : Idx))).toRingHom) ≫
        flagPolynomialPivot k (w a) from h]
  let e := (bigCellPivotPolynomialEquiv k (w a)).toAlgHom
  let g : MvPolynomial (FlagChartIndex n) k →ₐ[k] P := rename (fun i => .inl (a, i))
  let p : Spec (CommRingCat.of (bigCellRing k (w a))) ⟶ FlagScheme k n := bigCellChart k (w a)
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ≫ p = _
  rw [← Category.assoc, ← Spec.map_comp]
  have he := spec_map_comp_bigCellChart (w a) (g.comp e)
  exact he.trans (congrArg (FlagScheme.ofRingFlag k)
      (matrixFlag_congr' (flagPivot_polynomial_map_frame k w a)))

/-- After a change of coefficient algebra, the same projection is the flag of the evaluated
frame. -/
theorem conormalAmbientPivot_flagProjection_map {A : Type u} [CommRing A] [Algebra k A]
    (w : ι → Equiv.Perm (Fin n)) (f : P →ₐ[k] A) (a : ι) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (conormalAmbientPivot k w).left ≫
      (conormalAmbientProjection k (Option.some a)).left =
      FlagScheme.ofRingFlag k (conormalChartFlag w (f ∘ MvPolynomial.X) a) := by
  rw [conormalAmbientPivot_flagProjection]
  let : Algebra P A := f.toRingHom.toAlgebra
  let : IsScalarTower k P A := IsScalarTower.of_algHom f
  change Spec.map (CommRingCat.ofHom (algebraMap P A)) ≫
    FlagScheme.ofRingFlag k (matrixFlag (conormalChartFrame w MvPolynomial.X a)
      (conormalChartFrame_det_isUnit w MvPolynomial.X a)) = _
  rw [FlagScheme.ofRingFlag_baseChange, matrixFlag_map _ _
    (isUnit_det_map f.toRingHom (conormalChartFrame_det_isUnit w MvPolynomial.X a))]
  exact congrArg (FlagScheme.ofRingFlag k)
      (matrixFlag_congr' (conormalChartFrame_map_ringHom f.toRingHom w _ a))

private theorem conormalAmbientEndProjection (w : ι → Equiv.Perm (Fin n)) :
    (conormalAmbientPivot k w).left ≫ (conormalAmbientProjection k none).left =
      Spec.map (CommRingCat.ofHom (conormalEndomorphismCoordinates k w).toRingHom) :=
  congrArg Over.Hom.left (conormalAmbientPivot_none k w)

private theorem conormalAmbientEnd_eq_of_agree {A : Type u} [CommRing A]
    (w v : ι → Equiv.Perm (Fin n)) (f g : P →+* A)
    (h : Spec.map (CommRingCat.ofHom f) ≫ (conormalAmbientPivot k w).left =
      Spec.map (CommRingCat.ofHom g) ≫ (conormalAmbientPivot k v).left) (a : ι) :
    conormalChartMatrix w (f ∘ MvPolynomial.X) a =
        conormalChartMatrix v (g ∘ MvPolynomial.X) a := by
  let fw := f.comp (conormalEndomorphismCoordinates k w).toRingHom
  let gv := g.comp (conormalEndomorphismCoordinates k v).toRingHom
  have h₁ : Spec.map (CommRingCat.ofHom fw) = Spec.map (CommRingCat.ofHom gv) := by
    change Spec.map
      (CommRingCat.ofHom (conormalEndomorphismCoordinates k w).toRingHom ≫ CommRingCat.ofHom f) =
      Spec.map
          (CommRingCat.ofHom (conormalEndomorphismCoordinates k v).toRingHom ≫ CommRingCat.ofHom g)
    rw [Spec.map_comp, Spec.map_comp, ← conormalAmbientEndProjection k w,
      ← conormalAmbientEndProjection k v,
      ← Category.assoc, ← Category.assoc, h]
  have h₂ : fw = gv := congrArg CommRingCat.Hom.hom (Spec.map_injective h₁)
  ext i j
  have hx := RingHom.congr_fun h₂ (MvPolynomial.X (a, i, j))
  change f ((conormalEndomorphismCoordinates k w) (MvPolynomial.X (a, i, j))) =
    g ((conormalEndomorphismCoordinates k v) (MvPolynomial.X (a, i, j))) at hx
  rw [conormalEndomorphismCoordinates, conormalEndomorphismCoordinates, aeval_X, aeval_X] at hx
  exact (congr_fun (congr_fun (conormalChartMatrix_map_ringHom f w MvPolynomial.X a) i)
      j).symm.trans
    (hx.trans (congr_fun (congr_fun (conormalChartMatrix_map_ringHom g v MvPolynomial.X a) i) j))

/-- Matching morphisms to the ambient scheme give exactly matching conormal ideals,
including on affine overlaps with nilpotents. -/
theorem conormalAmbientPivot_map_ideal_eq {A : Type u} [CommRing A]
    (w v : ι → Equiv.Perm (Fin n)) (f g : P →+* A)
    (h : Spec.map (CommRingCat.ofHom f) ≫ (conormalAmbientPivot k w).left =
      Spec.map (CommRingCat.ofHom g) ≫ (conormalAmbientPivot k v).left) :
    Ideal.map f (conormalChartIdeal k w) = Ideal.map g (conormalChartIdeal k v) := by
  let p := Spec.map (CommRingCat.ofHom f)
  let q := Spec.map (CommRingCat.ofHom g)
  have hB : p ≫ Spec.map (CommRingCat.ofHom (algebraMap k P)) =
      q ≫ Spec.map (CommRingCat.ofHom (algebraMap k P)) := by
    have he := congrArg (fun t => t ≫ (conormalAmbientOver k ι n).hom) h
    simp only [Category.assoc, Over.w] at he
    exact he
  let : Algebra k A := affinePointPairAlgebra k p q hB
  let f' := affinePointPairLeftHom k p q hB
  let g' := affinePointPairRightHom k p q hB
  have hf : f'.toRingHom = f := by
    change (Spec.preimage p).hom = f
    simp [p]
  have hg : g'.toRingHom = g := by
    change (Spec.preimage q).hom = g
    simp [q]
  apply conormalChartIdeal_map_eq_of_agree
  · intro a
    let proj := (conormalAmbientProjection (ι := ι) (n := n) k (Option.some a)).left
    have hEw : FlagScheme.ofRingFlag k (conormalChartFlag w (f ∘ MvPolynomial.X) a) =
        (p ≫ (conormalAmbientPivot k w).left) ≫ proj := by
      rw [Category.assoc]
      have hw := (conormalAmbientPivot_flagProjection_map k w f' a).symm
      have hf' : conormalChartFlag w (f' ∘ MvPolynomial.X) a =
          conormalChartFlag w (f ∘ MvPolynomial.X) a :=
        congrArg (fun m : P →+* A => conormalChartFlag w (m ∘ MvPolynomial.X) a) hf
      rw [← hf']
      rw [hf] at hw
      exact hw
    have hEv : FlagScheme.ofRingFlag k (conormalChartFlag v (g ∘ MvPolynomial.X) a) =
        (q ≫ (conormalAmbientPivot k v).left) ≫ proj := by
      rw [Category.assoc]
      have hv := (conormalAmbientPivot_flagProjection_map k v g' a).symm
      have hg' : conormalChartFlag v (g' ∘ MvPolynomial.X) a =
          conormalChartFlag v (g ∘ MvPolynomial.X) a :=
        congrArg (fun m : P →+* A => conormalChartFlag v (m ∘ MvPolynomial.X) a) hg
      rw [← hg']
      rw [hg] at hv
      exact hv
    have hEq := hEw.trans
        ((congrArg (fun t : Spec (.of A) ⟶ conormalAmbient k ι n => t ≫ proj) h).trans hEv.symm)
    exact FlagScheme.ofRingFlag_injective (R := k) (A := A) (n := n) hEq
  · exact conormalAmbientEnd_eq_of_agree k w v f g h

end

end Counting
