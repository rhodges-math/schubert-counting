module

public import SchubertCounting.Paper.CountingConormalDifferentialRank
public import SchubertCounting.Paper.CountingConormalOneForm
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
public import Mathlib.Tactic.MoveAdd
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Congruence.Ring
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
public import TauCeti.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.KrullDimension.ClosedCover

/-! # Dimension of irreducible subvarieties in cotangent charts -/

@[expose] public section

open KaehlerDifferential

namespace Counting

noncomputable section

universe u

/-- The dimension of a finite-type domain is the transcendence degree of its fraction field. -/
theorem ringKrullDim_eq_toNat_trdeg_fraction (k R : Type u) [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    ringKrullDim R = (Algebra.trdeg k (FractionRing R)).toNat := by
  let F := FractionRing R
  have hAlg : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  change ringKrullDim R = (Algebra.trdeg k F).toNat
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k, ← trdeg_add_eq k R (A := F),
    trdeg_eq_zero (R := R), add_zero]

/-- The generic tangent dimension of a finite-type domain is its Krull dimension. -/
theorem krullDim_eq_finrank_derivation_fraction (k R : Type u) [Field k] [PerfectField k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    ringKrullDim R = Module.finrank (FractionRing R)
      (Derivation k (FractionRing R) (FractionRing R)) := by
  let F := FractionRing R
  let : Algebra.EssFiniteType R F := .of_isLocalization F (nonZeroDivisors R)
  let : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k R F
  rw [ringKrullDim_eq_toNat_trdeg_fraction k R, finrank_derivation_eq_trdeg k (FractionRing R)]

section Chart

variable {k A ι : Type u} [Field k] [CommRing A] [Algebra k A]

/-- The fraction field of an integral closed subscheme in cotangent coordinates. -/
abbrev CotangentChartField {A ι : Type u} [CommRing A] (I : Ideal (MvPolynomial ι A)) :=
  FractionRing (MvPolynomial ι A ⧸ I)

/-- The generic image of a base function in a cotangent chart. -/
abbrev cotangentChartBase (I : Ideal (MvPolynomial ι A)) (a : A) : CotangentChartField I :=
  algebraMap A (CotangentChartField I) a

/-- The generic image of a fiber coordinate in a cotangent chart. -/
abbrev cotangentChartFiber (I : Ideal (MvPolynomial ι A)) (i : ι) : CotangentChartField I :=
  algebraMap (MvPolynomial ι A) (CotangentChartField I) (MvPolynomial.X i)

/-- A differential basis of the base and the fiber variables detect every
derivation of the function field of an integral cotangent-chart subscheme. -/
theorem cotangentChartDeriv_injective (I : Ideal (MvPolynomial ι A)) [I.IsPrime] (x : ι → A)
    (b : Module.Basis ι A Ω[A⁄k]) (hb : ∀ i, b i = D k A (x i)) :
    Function.Injective (fun d : Derivation k (CotangentChartField I) (CotangentChartField I) =>
      (d ∘ cotangentChartBase I ∘ x, d ∘ cotangentChartFiber I)) := by
  intro d e he
  let P := MvPolynomial ι A
  let R := P ⧸ I
  let L := CotangentChartField I
  let δ := d - e
  have hx (i) : δ (algebraMap A L (x i)) = 0 :=
    sub_eq_zero.mpr (congrFun (congrArg Prod.fst he) i)
  have hX (i) : δ (algebraMap P L (MvPolynomial.X i)) = 0 :=
    sub_eq_zero.mpr (congrFun (congrArg Prod.snd he) i)
  have hbase : (δ.compAlgebraMap A).liftKaehlerDifferential = 0 := by
    apply b.ext
    intro i
    rw [hb, Derivation.liftKaehlerDifferential_comp_D]
    exact hx i
  have hA (a : A) : δ (algebraMap A L a) = 0 := by
    change (δ.compAlgebraMap A) a = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D, hbase, LinearMap.zero_apply]
  have hP (p : P) : δ (algebraMap P L p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact hA a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hX, hp, smul_zero, smul_zero, add_zero]
  have hR (z : R) : δ (algebraMap R L z) = 0 := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hP p
  ext z
  apply sub_eq_zero.mp
  change δ z = 0
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective R z
  rw [Derivation.leibniz_div_const _ _ _ (hR q), hR p, smul_zero]

variable [Fintype ι] [PerfectField k] [Algebra.FiniteType k A]

/-- A differential basis on an affine domain has as many elements as its dimension. -/
theorem ringKrullDim_eq_card_kaehlerBasis [IsDomain A] (b : Module.Basis ι A Ω[A⁄k]) :
    ringKrullDim A = Fintype.card ι := by
  classical
  let F := FractionRing A
  let : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let bF := (b.baseChange F).map (tensorKaehlerEquivOfFormallyEtale k A F)
  let bD := bF.dualBasis.map (linearMapEquivDerivation k F)
  rw [krullDim_eq_finrank_derivation_fraction k A, Module.finrank_eq_card_basis bD]

/-- An irreducible subvariety of a cotangent chart on which the canonical one-form
vanishes generically has dimension at most that of the base. The differential
basis is formed by the exact one-forms of the chosen base functions. -/
theorem cotangent_chart_dimension_le [IsDomain A]
    (I : Ideal (MvPolynomial ι A)) [I.IsPrime] (x : ι → A)
    (b : Module.Basis ι A Ω[A⁄k]) (hb : ∀ i, b i = D k A (x i))
    (hθ : ∀ d : Derivation k (CotangentChartField I) (CotangentChartField I),
      ∑ i, cotangentChartFiber I i * d (cotangentChartBase I (x i)) = 0) :
    ringKrullDim (MvPolynomial ι A ⧸ I) ≤ ringKrullDim A := by
  have h := cotangent_finrank_le_of_injective (cotangentChartBase I ∘ x) (cotangentChartFiber I)
    (cotangentChartDeriv_injective I x b hb) hθ
  rw [krullDim_eq_finrank_derivation_fraction k (MvPolynomial ι A ⧸ I),
    ringKrullDim_eq_card_kaehlerBasis b]
  exact_mod_cast h

end Chart

end

end Counting
