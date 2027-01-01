module

public import SchubertCounting.Paper.CountingConormalAffineOver
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.Topology.UniformSpace.Compact

/-! # Products of affine spaces using disjoint polynomial variables -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

noncomputable section

universe u
variable (k : Type u) [CommRing k] {J : Type u} (d : J → Type u)

/-- The family of affine spaces attached to the variable groups. -/
abbrev affineSpaceOverFamily (j : J) : Over (Spec (CommRingCat.of k)) :=
  affineSchemeOver k (MvPolynomial (d j) k)

/-- The morphism to one factor of the affine space on the total set of variables. -/
def affineSpaceOverProjection (j : J) :
    affineSchemeOver k (MvPolynomial (Σ j, d j) k) ⟶ affineSpaceOverFamily k d j :=
  affineOverSpecMap k (MvPolynomial.rename (Sigma.mk j))

/-- The total polynomial space is a product of the group-indexed polynomial spaces. -/
def affineSpaceOverFan : Fan (affineSpaceOverFamily k d) :=
  Fan.mk (affineSchemeOver k (MvPolynomial (Σ j, d j) k)) (affineSpaceOverProjection k d)

/-- The morphism to the affine space on all variables whose coordinates are read off the legs of a
fan. -/
def affineSpaceOverFanLift (s : Fan (affineSpaceOverFamily k d)) :
    s.pt ⟶ affineSchemeOver k (MvPolynomial (Σ j, d j) k) :=
  let _ := overGlobalAlgebra k s.pt
  affineOverFromGlobal k (MvPolynomial.aeval fun p : Σ j, d j =>
    affineOverRead k (s.proj p.1) (MvPolynomial.X p.2))

/-- The scheme on all polynomial variables represents the relative product. -/
def affineSpaceOverFanIsLimit : IsLimit (affineSpaceOverFan k d) := by
  refine Fan.IsLimit.mk (affineSpaceOverFan k d) (affineSpaceOverFanLift k d) ?_ ?_
  · intro s j
    let : Algebra k Γ(s.pt.left, ⊤) := overGlobalAlgebra k s.pt
    apply affineOverRead_injective k
    change affineOverRead k (affineSpaceOverFanLift k d s ≫ affineSpaceOverProjection k d j) = _
    rw [affineSpaceOverProjection, affineOverRead_comp_specMap, affineSpaceOverFanLift,
      affineOverRead_fromGlobal]
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, aeval_X]
  · intro s m hm
    let : Algebra k Γ(s.pt.left, ⊤) := overGlobalAlgebra k s.pt
    apply affineOverRead_injective k
    rw [affineSpaceOverFanLift, affineOverRead_fromGlobal]
    apply MvPolynomial.algHom_ext
    rintro ⟨j, i⟩
    have he := hm j
    change m ≫ affineOverSpecMap k (MvPolynomial.rename (Sigma.mk j)) = s.proj j at he
    let p : s.pt ⟶ affineSchemeOver k (MvPolynomial (Σ j, d j) k) := m
    let r : MvPolynomial (d j) k →ₐ[k] MvPolynomial (Σ j, d j) k := rename (Sigma.mk j)
    have hRead : affineOverRead k (p ≫ affineOverSpecMap k r) (MvPolynomial.X i) =
        affineOverRead k p (MvPolynomial.X ⟨j, i⟩) :=
      (DFunLike.congr_fun (affineOverRead_comp_specMap k r p) (MvPolynomial.X i)).trans
        (congrArg (affineOverRead k p) (rename_X (Sigma.mk j) i))
    rw [aeval_X]
    exact hRead.symm.trans (congrArg (fun f => affineOverRead k f (MvPolynomial.X i)) he)

variable [Fintype J]

/-- A canonical product comparison for a finite family of affine spaces. -/
def affineSpaceOverProductIso :
    affineSchemeOver k (MvPolynomial (Σ j, d j) k) ≅ ∏ᶜ (affineSpaceOverFamily k d) :=
  (affineSpaceOverFanIsLimit k d).conePointUniqueUpToIso
      (productIsProduct (affineSpaceOverFamily k d))

/-- The product isomorphism of affine spaces is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem affineSpaceOverProductIso_hom_π (j : J) :
    (affineSpaceOverProductIso k d).hom ≫ Pi.π (affineSpaceOverFamily k d) j =
      affineSpaceOverProjection k d j :=
  (productIsProduct (affineSpaceOverFamily k d)).fac (affineSpaceOverFan k d) (.mk j)

end

end Counting
