module

public import SchubertCounting.Paper.CountingTensorGaussRefine
public import Mathlib.Algebra.Order.Monoid.Prod

/-! # Primary Gauss values at arbitrary central costs

The refined exponent order chooses one least monomial. Projecting its value to
the primary group recovers the Gauss minimum, even at costs with ties.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields MNSeries Matrix Multiplicative

noncomputable section

variable {Γ ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [LinearOrder ι] [WellFoundedLT ι]

local notation "G" => GaussRefinedGroup Γ ι
local notation "E" => (ι →₀ ℕ)

/-- Forget the exponent-vector refinement. -/
def gaussPrimary : G →+ Γ where
  toFun p := (ofLex p).1
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsOrderedAddMonoid Γ] [WellFoundedLT ι] in
/-- The primary cost is monotone. -/
theorem gaussPrimary_monotone : Monotone (gaussPrimary : G → Γ) :=
  Prod.Lex.monotone_fst_ofLex

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] [LinearOrder ι] [WellFoundedLT ι] in
/-- The primary cost of a refined element is its weight. -/
@[simp] theorem gaussPrimary_refine (w : E →+ Γ) (d : E) :
    gaussPrimary (gaussRefinement w d) = w d := rfl

omit [IsOrderedAddMonoid Γ] in
/-- A nonempty finite support has a refined least exponent, which also minimizes primary cost. -/
theorem exists_gauss_minimum (s : Finset E) (hs : s.Nonempty) (w : E →+ Γ) :
    ∃ d ∈ s, (∀ e ∈ s, gaussRefinement w d ≤ gaussRefinement w e) ∧
      (∀ e ∈ s, w d ≤ w e) := by
  obtain ⟨d, hd, hmin⟩ := s.exists_min_image (gaussRefinement w) hs
  exact ⟨d, hd, hmin, fun e he => gaussPrimary_monotone (hmin e he)⟩

/-- The projection from the refined value group preserves order, addition, and infinity. -/
def projectGauss : WithTop G →+o WithTop Γ where
  toFun := WithTop.map gaussPrimary
  map_zero' := rfl
  map_add' a b := by
    cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> rfl
  monotone' := gaussPrimary_monotone.withTop_map

/-- Extend the central-variable costs additively to monomial exponents. -/
def gaussCosts (w : ι → Γ) : E →+ Γ :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun n => n • w i
      map_zero' := zero_nsmul _
      map_add' := fun m n => add_nsmul _ m n }

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] [LinearOrder ι] [WellFoundedLT ι] in
/-- The cost of `n` times a basis vector is `n` times its weight. -/
@[simp] theorem gaussCosts_single (w : ι → Γ) (i : ι) (n : ℕ) :
    gaussCosts w (Finsupp.single i n) = n • w i := by
  rw [gaussCosts, Finsupp.liftAddHom_apply_single]
  rfl

section Polynomial

variable {D : Type*} [DivisionRing D]
variable {T : Type*} [AddMonoid T]

/-- The coefficients of a polynomial evaluated at central series monomials. -/
theorem centralPolynomial_coeff (w : T →+ Γ) (P : AddMonoidAlgebra D T) (a : Γ) :
    (centralMonoidAlgebraSeries w P).coeff (ofAdd a) =
      ∑ d ∈ P.coeff.support, if a = w d then P.coeff d else 0 := by
  have hP : ∑ d ∈ P.coeff.support, AddMonoidAlgebra.single d (P.coeff d) = P :=
    AddMonoidAlgebra.sum_coeff_single P
  change (MNSeries.coeffHom (ofAdd a)) (centralMonoidAlgebraSeries w P) = _
  conv_lhs => rw [← hP, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (centralMonoidAlgebraSeries w (AddMonoidAlgebra.single d (P.coeff d))).coeff (ofAdd a) = _
  rw [centralMonoidAlgebraSeries_single, MNSeries.coeff_single]
  rfl

/-- For injective weights, the coefficient at the weight of `a` is the coefficient at `a`. -/
theorem centralPolynomial_coeff_selected (w : T →+ Γ) (hw : Function.Injective w)
    (P : AddMonoidAlgebra D T) (a : T) :
    (centralMonoidAlgebraSeries w P).coeff (ofAdd (w a)) = P.coeff a := by
  classical
  rw [centralPolynomial_coeff, Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro d _ hd
    exact ite_eq_right (fun h => hd (hw h.symm))
  · intro ha
    rw [ite_eq_left rfl]
    exact Finsupp.notMem_support_iff.mp ha

/-- For injective weights, polynomials embed into the central series. -/
theorem centralPolynomial_injective (w : T →+ Γ) (hw : Function.Injective w) :
    Function.Injective (centralMonoidAlgebraSeries (D := D) w) := by
  intro P Q h
  apply AddMonoidAlgebra.ext
  ext a
  rw [← centralPolynomial_coeff_selected w hw P a,
    ← centralPolynomial_coeff_selected w hw Q a, h]

/-- The first refined series exponent of a polynomial is its least supported monomial. -/
theorem leadingVal_centralPolynomial (w : T →+ Γ) (hw : Function.Injective w)
    (P : AddMonoidAlgebra D T) {a : T} (ha : a ∈ P.coeff.support)
    (hmin : ∀ d ∈ P.coeff.support, w a ≤ w d) :
    leadingVal (centralMonoidAlgebraSeries w P) = (w a : Γ) := by
  let F := centralMonoidAlgebraSeries w P
  have hFa : F.coeff (ofAdd (w a)) ≠ 0 := by
    rw [centralPolynomial_coeff_selected w hw]
    exact Finsupp.mem_support_iff.mp ha
  have hn : F ≠ 0 := fun hz => hFa (hz.symm ▸ MNSeries.coeff_zero _)
  change leadingVal F = _
  rw [leadingVal_apply_of_ne hn, WithTop.coe_inj]
  have ho : F.order ≤ ofAdd (w a) := order_le hFa
  refine le_antisymm ho ?_
  by_contra hlt
  have hc := order_mem_support hn
  change (centralMonoidAlgebraSeries w P).coeff (ofAdd F.order.toAdd) ≠ 0 at hc
  rw [centralPolynomial_coeff] at hc
  apply hc
  refine Finset.sum_eq_zero fun d hd => ?_
  split
  · rename_i h
    exact (hlt (by rw [h]; exact hmin d hd)).elim
  · rfl

end Polynomial

end

end Counting.GaussSeries
