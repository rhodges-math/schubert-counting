module

public import SchubertCounting.Paper.CountingConormalAffineProduct
public import SchubertCounting.Paper.CountingConormalCoordinateChange
public import SchubertCounting.Paper.CountingConormalOverProductOpen
public import SchubertCounting.Paper.CountingFlagPivotDimension

/-! # The pivot open cover of the flag and endomorphism product -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties MvPolynomial
open FlagVarieties.Foundations.QuotientCharts

noncomputable section

universe u

variable (k : Type u) [CommRing k] {ι : Type u} {n : ℕ}
local notation "Base" => Spec (CommRingCat.of k)

/-- The affine presentation of one flag pivot. -/
def flagPolynomialPivot (w : Equiv.Perm (Fin n)) :
    Spec (CommRingCat.of (MvPolynomial (FlagChartIndex n) k)) ⟶ FlagScheme k n :=
  Spec.map (CommRingCat.ofHom (bigCellPivotPolynomialEquiv k w).toAlgHom.toRingHom) ≫
      bigCellChart k w

/-- The affine presentation of a flag pivot is an open immersion. -/
instance flagPolynomialPivot_isOpenImmersion (w : Equiv.Perm (Fin n)) :
    IsOpenImmersion (flagPolynomialPivot k w) := by
  let g : Spec (.of (bigCellRing k w)) ⟶ FlagScheme k n := bigCellChart k w
  let : IsOpenImmersion g := selectedFlagChartSchemeChart_open k n (bigCellSelection w)
  let e := Scheme.Spec.mapIso (bigCellPivotPolynomialEquiv k w).toRingEquiv.toCommRingCatIso.op
  exact IsOpenImmersion.comp e.hom g

/-- The affine presentation of a flag pivot lies over the base. -/
theorem flagPolynomialPivot_over (w : Equiv.Perm (Fin n)) :
    flagPolynomialPivot k w ≫ FlagScheme.toSpec k n =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (FlagChartIndex n) k))) := by
  let e := bigCellPivotPolynomialEquiv k w
  let p : Spec (.of (MvPolynomial (FlagChartIndex n) k)) ⟶ bigCellChartScheme k w :=
    Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
  have hp : bigCellChart k w ≫ FlagScheme.toSpec k n =
      Spec.map (CommRingCat.ofHom (algebraMap k (bigCellRing k w))) := by
    exact (congrArg (fun g : Spec (.of (bigCellRing k w)) ⟶ FlagScheme k n =>
      g ≫ FlagScheme.toSpec k n) (bigCellChart_eq_ofRingFlag k w)).trans
      (FlagScheme.ofRingFlag_toSpec (bigCellUniversalFlag k w))
  calc
    _ = p ≫ (bigCellChart k w ≫ FlagScheme.toSpec k n) := Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (FlagChartIndex n) k))) :=
      congrArg (fun g => p ≫ g) hp |>.trans
        ((Spec.map_comp _ _).symm.trans
            (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))))

/-- An affine polynomial pivot chart, with its morphism over the coefficient ring. -/
def flagPolynomialPivotOver (w : Equiv.Perm (Fin n)) :
    affineSchemeOver k (MvPolynomial (FlagChartIndex n) k) ⟶ Over.mk (FlagScheme.toSpec k n) :=
  Over.homMk (flagPolynomialPivot k w) (flagPolynomialPivot_over k w)

/-- The image of the affine presentation of a flag pivot is its big cell. -/
theorem flagPolynomialPivot_opensRange (w : Equiv.Perm (Fin n)) :
    (flagPolynomialPivot k w).opensRange = bigCell k w := by
  let g : Spec (.of (bigCellRing k w)) ⟶ FlagScheme k n := bigCellChart k w
  let : IsOpenImmersion g := selectedFlagChartSchemeChart_open k n (bigCellSelection w)
  exact Scheme.Hom.opensRange_comp_of_isIso
    (Scheme.Spec.mapIso (bigCellPivotPolynomialEquiv k w).toRingEquiv.toCommRingCatIso.op).hom g

/-- The finite product consists of the reference flags and one affine space containing
all their standard-basis endomorphism entries. -/
abbrev conormalAmbientFactor (ι : Type u) (n : ℕ) : Option ι → Over Base
  | none => affineSchemeOver k (MvPolynomial (ι × Fin n × Fin n) k)
  | some _ => Over.mk (FlagScheme.toSpec k n)

variable [Fintype ι]

/-- The ambient product of reference flags and endomorphism matrices, as a scheme over the base. -/
abbrev conormalAmbientOver (ι : Type u) [Fintype ι] (n : ℕ) : Over Base :=
  ∏ᶜ (conormalAmbientFactor k ι n)

/-- The product of complete reference flags and candidate endomorphism matrices. -/
abbrev conormalAmbient (ι : Type u) [Fintype ι] (n : ℕ) : Scheme.{u} :=
  (conormalAmbientOver k ι n).left

/-- The flag and matrix projections of the ambient scheme. -/
abbrev conormalAmbientProjection (j : Option ι) :
    conormalAmbientOver k ι n ⟶ conormalAmbientFactor k ι n j :=
  Pi.π (conormalAmbientFactor k ι n) j

/-- The variables of the product chart in the matrix factor and each flag factor. -/
abbrev conormalAmbientPivotVars (ι : Type u) (n : ℕ) : Option ι → Type u
  | none => ι × Fin n × Fin n
  | some _ => ULift.{u} (FlagChartIndex n)

/-- Grouping the variables by factor is a reindexing of the chart coordinates. -/
def conormalAmbientPivotVarsEquiv :
    ((j : Option ι) × conormalAmbientPivotVars ι n j) ≃ ConormalChartIndex ι n where
  toFun
    | ⟨none, p⟩ => Sum.inr p
    | ⟨some a, p⟩ => Sum.inl (a, p.down)
  invFun
    | Sum.inl (a, p) => ⟨some a, ULift.up p⟩
    | Sum.inr p => ⟨none, p⟩
  left_inv := fun ⟨j, p⟩ => by cases j <;> rfl
  right_inv := fun j => by cases j <;> rfl

/-- A coefficient-algebra isomorphism induces an isomorphism of the relative spectra. -/
def affineOverSpecIso {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) : affineSchemeOver k B ≅ affineSchemeOver k A :=
  Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op)
    (Over.w (affineOverSpecMap k e.toAlgHom))

/-- The variable type of a flag chart can be lifted to the universe of the tuple index. -/
def flagPivotLiftIso : affineSchemeOver k (MvPolynomial (ULift.{u} (FlagChartIndex n)) k) ≅
    affineSchemeOver k (MvPolynomial (FlagChartIndex n) k) :=
  affineOverSpecIso k (renameEquiv k Equiv.ulift.symm)

/-- The factors of a product pivot chart: the identity on the matrix space and the flag pivots. -/
def conormalAmbientPivotFactor (w : ι → Equiv.Perm (Fin n)) :
    ∀ j, affineSpaceOverFamily k (conormalAmbientPivotVars ι n) j ⟶ conormalAmbientFactor k ι n j
  | none => 𝟙 _
  | some a => (flagPivotLiftIso k).hom ≫ flagPolynomialPivotOver k (w a)

/-- Each factor of a product pivot chart is an open immersion. -/
instance conormalPivotFactor_isOpenImmersion (w : ι → Equiv.Perm (Fin n))
    (j : Option ι) :
    IsOpenImmersion (conormalAmbientPivotFactor k w j).left := by
  cases j with
  | none => change IsOpenImmersion (𝟙 _); infer_instance
  | some a =>
    change IsOpenImmersion
        ((Over.forget Base).map (flagPivotLiftIso (n := n) k).hom ≫ flagPolynomialPivot k (w a))
    infer_instance

/-- The algebra isomorphism from the product's polynomial variables to frame coordinates. -/
def conormalAmbientPivotCoordinateEquiv (w : ι → Equiv.Perm (Fin n)) :
    MvPolynomial ((j : Option ι) × conormalAmbientPivotVars ι n j) k ≃ₐ[k]
      MvPolynomial (ConormalChartIndex ι n) k :=
  (MvPolynomial.renameEquiv k conormalAmbientPivotVarsEquiv).trans (conormalFrameCoordinateEquiv w)

/-- The scheme isomorphism from the frame coordinates to the product of polynomial spaces. -/
def conormalAmbientPivotProductIso (w : ι → Equiv.Perm (Fin n)) :
    affineSchemeOver k (MvPolynomial (ConormalChartIndex ι n) k) ≅
      ∏ᶜ (affineSpaceOverFamily k (conormalAmbientPivotVars ι n)) :=
  (affineOverSpecIso k (conormalAmbientPivotCoordinateEquiv k w)).trans
      (affineSpaceOverProductIso k (conormalAmbientPivotVars ι n))

/-- A product pivot chart on the ambient flag and endomorphism scheme. -/
def conormalAmbientPivot (w : ι → Equiv.Perm (Fin n)) :
    affineSchemeOver k (MvPolynomial (ConormalChartIndex ι n) k) ⟶ conormalAmbientOver k ι n :=
  (conormalAmbientPivotProductIso k w).hom ≫ Limits.Pi.map (conormalAmbientPivotFactor k w)

/-- A product pivot chart is an open immersion. -/
instance conormalAmbientPivot_isOpenImmersion (w : ι → Equiv.Perm (Fin n)) :
    IsOpenImmersion (conormalAmbientPivot k w).left := by
  change IsOpenImmersion ((Over.forget Base).map (conormalAmbientPivotProductIso k w).hom ≫
    (Limits.Pi.map (conormalAmbientPivotFactor k w)).left)
  infer_instance

/-- The image of a product pivot chart is the product open of its factors. -/
theorem conormalAmbientPivot_opensRange (w : ι → Equiv.Perm (Fin n)) :
    (conormalAmbientPivot k w).left.opensRange =
        overProductOpen (conormalAmbientPivotFactor k w) := by
  change ((Over.forget Base).map (conormalAmbientPivotProductIso k w).hom ≫
    (Limits.Pi.map (conormalAmbientPivotFactor k w)).left).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, overProductMap_opensRange]

/-- Every point of the flag and endomorphism product lies in a product pivot chart. -/
theorem exists_mem_conormalAmbientPivot (x : conormalAmbient k ι n) :
    ∃ w : ι → Equiv.Perm (Fin n), x ∈ Set.range (conormalAmbientPivot k w).left := by
  choose w hw using
    fun a : ι => exists_mem_bigCell k ((conormalAmbientProjection k (.some a)).left x)
  refine ⟨w, ?_⟩
  have hx : x ∈ (conormalAmbientPivot k w).left.opensRange := by
    rw [conormalAmbientPivot_opensRange, mem_overProductOpen]
    intro j
    cases j with
    | none =>
      exact ⟨(conormalAmbientProjection k none).left x, rfl⟩
    | some a =>
      change (conormalAmbientProjection k (.some a)).left x ∈
        (((Over.forget Base).map (flagPivotLiftIso (n := n) k).hom) ≫
            flagPolynomialPivot k (w a)).opensRange
      rw [Scheme.Hom.opensRange_comp_of_isIso, flagPolynomialPivot_opensRange]
      exact hw a
  exact hx

/-- The product of complete flags and endomorphisms has its ordinary affine pivot cover. -/
def conormalAmbientOpenCover : (conormalAmbient k ι n).OpenCover where
  I₀ := ι → Equiv.Perm (Fin n)
  X _ := Spec (CommRingCat.of (MvPolynomial (ConormalChartIndex ι n) k))
  f w := (conormalAmbientPivot k w).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => by
      obtain ⟨w, y, hy⟩ := exists_mem_conormalAmbientPivot k x
      exact ⟨w, y, hy⟩, inferInstance⟩

end

end Counting
