module

public import SchubertCounting.Paper.CountingCotangentChartDimension
public import SchubertCounting.GroupActions.Varieties.AffineTangent
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import TauCeti.RingTheory.KrullDimension.Quotient

/-! # The canonical one-form on a dense smooth open -/

@[expose] public section

open KaehlerDifferential GroupActions

namespace Counting

noncomputable section

universe u

section Vanishing

variable {k S ι : Type u} [Field k] [IsAlgClosed k] [Fintype ι]
variable [CommRing S] [IsReduced S] [Algebra k S] [Algebra.Smooth k S]

/-- Composition with a rational point turns a derivation into the corresponding
point-valued tangent vector. -/
private def evaluateDerivation (p : S →ₐ[k] k) (d : Derivation k S S) :
    Derivation k S (PointAlgebra p) :=
  let pₗ : S →ₗ[S] PointAlgebra p :=
    { toFun := p
      map_add' := map_add p
      map_smul' := fun a b => map_mul p a b }
  pₗ.compDer d

/-- On a reduced smooth affine variety, a one-form vanishing on every rational
tangent vector is zero. Smoothness makes the module of differentials projective,
and rational points separate scalar functions. -/
theorem oneForm_eq_zero_of_rational_tangent (x y : ι → S)
    (hθ : ∀ (p : S →ₐ[k] k) (d : Derivation k S (PointAlgebra p)),
      ∑ i, p (y i) * PointAlgebra.algEquivSelf p (d (x i)) = 0) :
    (∑ i, y i • D k S (x i)) = 0 := by
  let ω : Ω[S⁄k] := ∑ i, y i • D k S (x i)
  have hdual (f : Ω[S⁄k] →ₗ[S] S) : f ω = 0 := by
    apply isNilpotent_iff_eq_zero.mp
    apply (TauCeti.forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := k) _).mp
    intro p
    let d := f.compDer (D k S)
    have hp := hθ p (evaluateDerivation p d)
    have he (a : S) : PointAlgebra.algEquivSelf p (evaluateDerivation p d a) = p (f (D k S a)) :=
      rfl
    simpa only [ω, map_sum, map_smul, smul_eq_mul, map_mul, he] using hp
  obtain ⟨e, he⟩ := (inferInstance : Module.Projective S Ω[S⁄k]).out
  apply he.injective
  ext i
  rw [map_zero, zero_apply]
  exact hdual ((FunLike.evalLinearMap _ _ i).comp e)

end Vanishing

section Chart

variable {k A ι : Type u} [Field k] [IsAlgClosed k] [Fintype ι]
variable [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

local notation "P" => MvPolynomial ι A

/-- Cotangent dimension, expressed on an affine chart with the vanishing
hypothesis on the rational tangent spaces of any nonempty smooth principal open
of the irreducible subvariety. -/
theorem cotangent_dimension_of_dense_smooth
    (I : Ideal P) [I.IsPrime] (x : ι → A)
    (b : Module.Basis ι A Ω[A⁄k]) (hb : ∀ i, b i = D k A (x i))
    (s : P ⧸ I) (hs : s ≠ 0) [Algebra.Smooth k (Localization.Away s)]
    (hθ : ∀ (p : Localization.Away s →ₐ[k] k)
      (d : Derivation k (Localization.Away s) (PointAlgebra p)),
      ∑ i, p (algebraMap P (Localization.Away s) (MvPolynomial.X i)) *
        PointAlgebra.algEquivSelf p (d (algebraMap A (Localization.Away s) (x i))) = 0) :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set P)) ≤ ringKrullDim A := by
  let R := P ⧸ I
  let S := Localization.Away s
  let L := CotangentChartField I
  have : IsDomain S := Localization.Away.isDomain hs
  let xS (i : ι) := algebraMap A S (x i)
  let yS (i : ι) := algebraMap P S (MvPolynomial.X i)
  have hω := oneForm_eq_zero_of_rational_tangent xS yS hθ
  have hu : IsUnit (algebraMap R L s) :=
    isUnit_iff_ne_zero.mpr (fun h => hs (IsFractionRing.injective R L (h.trans (map_zero _).symm)))
  let g : S →ₐ[R] L := IsLocalization.Away.liftAlgHom (f := Algebra.ofId R L) s hu
  let : Algebra S L := g.toRingHom.toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let : IsScalarTower k S L := IsScalarTower.to₁₃₄ k R S L
  let : IsScalarTower P S L := IsScalarTower.to₁₃₄ P R S L
  let : IsScalarTower A S L := IsScalarTower.to₁₃₄ A R S L
  rw [Ideal.topologicalKrullDim_zeroLocus]
  apply cotangent_chart_dimension_le I x b hb
  intro d
  let dS := d.compAlgebraMap S
  have h := congrArg dS.liftKaehlerDifferential hω
  have hsum : (∑ i, algebraMap S L (yS i) * d (algebraMap S L (xS i))) = 0 := by
    simpa only [map_sum, map_smul, map_zero, Derivation.liftKaehlerDifferential_comp_D, dS,
      Derivation.compAlgebraMap_apply, Algebra.smul_def] using h
  have hx (i) : algebraMap S L (xS i) = cotangentChartBase I (x i) :=
    (IsScalarTower.algebraMap_apply A S L _).symm
  have hy (i) : algebraMap S L (yS i) = cotangentChartFiber I i :=
    (IsScalarTower.algebraMap_apply P S L _).symm
  rw [← hsum]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hy i).symm (congrArg d (hx i).symm)

end Chart

section Coordinates

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- The exact differential coordinate bases used for cotangent charts exist on
standard smooth affine charts. -/
theorem exists_exact_kaehler_basis [Algebra.IsStandardSmooth k A] :
    ∃ (m : ℕ) (x : Fin m → A) (b : Module.Basis (Fin m) A Ω[A⁄k]),
      ∀ i, b i = D k A (x i) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨p⟩⟩ := Algebra.IsStandardSmooth.out (R := k) (S := A)
  let j := (Set.range p.map)ᶜ
  let f : Fintype j := Fintype.ofFinite j
  let e := Fintype.equivFin j
  exact ⟨Fintype.card j, fun i => p.val (e.symm i), p.basisKaehler.reindex e,
    fun i => (p.basisKaehler.reindex_apply e i).trans (p.basisKaehler_apply (e.symm i))⟩

end Coordinates

end

end Counting
