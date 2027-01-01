module

public import SchubertCounting.Paper.CountingTensorGaussTerms
public import SchubertCounting.Paper.CountingGaussTransferSplitSeries
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # Refining the weights of central polynomial terms

The lexicographic exponent vector separates all monomials, even when their
primary weights tie. Polynomial evaluation at these refined central monomials
respects sums and products, including for matrix coefficients.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative

noncomputable section

variable {Γ ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [LinearOrder ι] [WellFoundedLT ι]

/-- The first coordinate is the Gauss weight and the second is the complete exponent vector. -/
abbrev GaussRefinedGroup (Γ ι : Type*) := Γ ×ₗ Lex (ι → ℤ)

/-- Use the full exponent vector to distinguish terms with equal central weights. -/
def gaussRefinement (w : (ι →₀ ℕ) →+ Γ) : (ι →₀ ℕ) →+ GaussRefinedGroup Γ ι where
  toFun p := toLex (w p, toLex fun i => (p i : ℤ))
  map_zero' := by
    apply ofLex.injective
    refine Prod.ext (w.map_zero) ?_
    apply ofLex.injective
    exact funext fun _ => Int.natCast_zero
  map_add' p q := by
    apply ofLex.injective
    refine Prod.ext (w.map_add _ _) ?_
    apply ofLex.injective
    exact funext fun _ => Int.natCast_add _ _

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] [LinearOrder ι] [WellFoundedLT ι] in
/-- Distinct central monomials remain distinct at every choice of primary costs. -/
theorem gaussRefinement_injective (w : (ι →₀ ℕ) →+ Γ) :
    Function.Injective (gaussRefinement w) := by
  intro p q h
  ext i
  exact Int.ofNat.inj (congrArg (fun x : GaussRefinedGroup Γ ι => (ofLex (ofLex x).2) i) h)

private theorem monomial_commute_const {D : Type*} [Ring D] (x : D) (p : Γ) :
    Commute (MNSeries.C x : MNSeries (Multiplicative Γ) D) (MNSeries.of (ofAdd p)) := by
  rw [show (MNSeries.C x : MNSeries (Multiplicative Γ) D) = MNSeries.single 1 x from
    MNSeries.C_apply x, MNSeries.of_apply]
  change MNSeries.single 1 x * MNSeries.single (ofAdd p) 1 =
    MNSeries.single (ofAdd p) 1 * MNSeries.single 1 x
  rw [MNSeries.single_mul_single, MNSeries.single_mul_single, one_mul, mul_one, one_mul, mul_one]

variable {T D : Type*} [AddMonoid T] [Ring D]

/-- The monoid map sending an exponent to the central series monomial at its weight under `w`. -/
def centralSeriesPowers (w : T →+ Γ) :
    Multiplicative T →* MNSeries (Multiplicative Γ) D :=
  MNSeries.of.comp w.toMultiplicative

/-- Constant series commute with the central monomials. -/
theorem centralSeriesPowers_commute (w : T →+ Γ) (x : D) (p : Multiplicative T) :
    Commute (MNSeries.C x) (centralSeriesPowers w p) :=
  monomial_commute_const x (w p.toAdd)

/-- Evaluate an additive monoid polynomial at central series monomials. -/
def centralMonoidAlgebraSeries (w : T →+ Γ) :
    AddMonoidAlgebra D T →+* MNSeries (Multiplicative Γ) D :=
  AddMonoidAlgebra.liftNCRingHom MNSeries.C (centralSeriesPowers w) (centralSeriesPowers_commute w)

/-- A monomial becomes the single term at its weight. -/
theorem centralMonoidAlgebraSeries_single (w : T →+ Γ) (i : T) (x : D) :
    centralMonoidAlgebraSeries w (AddMonoidAlgebra.single i x) =
      MNSeries.single (ofAdd (w i)) x := by
  have h := AddMonoidAlgebra.liftNCRingHom_single MNSeries.C (centralSeriesPowers w)
    (centralSeriesPowers_commute w) i x
  change centralMonoidAlgebraSeries w (AddMonoidAlgebra.single i x) =
    MNSeries.C x * MNSeries.of (ofAdd (w i)) at h
  rw [h, MNSeries.C_apply]
  rw [MNSeries.of_apply, MNSeries.single_mul_single, one_mul, mul_one]

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The polynomial homomorphism also evaluates matrix coefficients entry by entry. -/
def centralMatrixAlgebraSeries (w : T →+ Γ) :
    AddMonoidAlgebra (Matrix n n K) T →+* Matrix n n (MNSeries (Multiplicative Γ) K) :=
  (splitSeriesHom (RingHom.id (Matrix n n K))).comp (centralMonoidAlgebraSeries w)

end

end Counting.GaussSeries
