module

public import SchubertCounting.Paper.CountingCentralMultivarCoeffMap
public import SchubertCounting.Paper.CountingOrderPriceCentralLaur
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Integer

/-!
# Gauss values of polynomials

Let `ν` be the Gauss valuation on `D'(q)`, trivial on the constants. The Gauss value of a
polynomial is the least cost of a monomial in its support.

* `fractionGaussValue_ofPoly_eq`: the Gauss value of a polynomial is its least cost.
* `exists_common_clear`: finitely many fractions have a common denominator.
* `add_inf_withTop`: adding a finite value commutes with a finite minimum.
* `renameFrac`, `renameFrac_algebraMap`: the field map induced by an injective renaming of the
  indeterminates, which is the renaming of variables on polynomials.
-/

@[expose] public section

namespace Counting.AnchorColumn

open CentralMultivar GaussSeries OrderPrice Finset

noncomputable section

section Gauss

variable {D ι : Type*} [Field D] [Fintype ι] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [LinearOrder ι] [WellFoundedLT ι]

local notation "E" => (ι →₀ ℕ)

/-- **The Gauss value of a polynomial** is the least cost of a monomial in its support. -/
theorem fractionGaussValue_ofPoly_eq (w : E →+ Γ) (P : Polys D ι) :
    fractionGaussValue w (ofPoly P) =
      P.coeff.support.inf fun e => ((w e : Γ) : WithTop Γ) := by
  by_cases hP : P = 0
  · subst hP
    simp
  · have hn : P.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h => hP (AddMonoidAlgebra.ext h))
    obtain ⟨a, ha, hmin, hmin'⟩ := exists_gauss_minimum P.coeff.support hn w
    rw [fractionGaussValue_ofPoly w P ha hmin]
    exact le_antisymm (Finset.le_inf fun e he => WithTop.coe_le_coe.2 (hmin' e he))
      (Finset.inf_le ha)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- Finitely many fractions have a common denominator. -/
theorem exists_common_clear {J : Type*} [Fintype J] (c : J → Frac D ι) :
    ∃ Q : Polys D ι, Q ≠ 0 ∧ ∃ P : J → Polys D ι, ∀ j, ofPoly Q * c j = ofPoly (P j) := by
  classical
  choose p q hq h using fun j => exists_clear_left (c j)
  refine ⟨∏ j, q j, Finset.prod_ne_zero_iff.mpr fun j _ => hq j,
    fun j => (∏ k ∈ univ.erase j, q k) * p j, fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (mem_univ j), map_mul, mul_assoc, h j, map_mul]

/-- Adding a finite value commutes with a finite minimum. -/
theorem add_inf_withTop {J : Type*} [Fintype J] (x : Γ) (f : J → WithTop Γ) :
    (x : WithTop Γ) + univ.inf f = univ.inf fun j => (x : WithTop Γ) + f j := by
  apply le_antisymm
  · exact Finset.le_inf fun j _ => add_le_add le_rfl (Finset.inf_le (mem_univ j))
  · by_cases hne : (univ : Finset J).Nonempty
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf _ hne f
      rw [hj]
      exact Finset.inf_le (f := fun j => (x : WithTop Γ) + f j) (mem_univ j)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.inf_empty, Finset.inf_empty]
      exact le_top

variable {D' : Type*} [Field D']

end Gauss

section Indep

open MvPolynomial

variable {K V₁ V₂ : Type*} [Field K] {f : V₁ → V₂}

local notation "TF₁" => FractionRing (MvPolynomial V₁ K)
local notation "TF₂" => FractionRing (MvPolynomial V₂ K)

/-- An injective renaming of the indeterminates, followed by the inclusion into the fraction field,
is injective. -/
theorem rename_frac_injective (hf : Function.Injective f) :
    Function.Injective ((algebraMap (MvPolynomial V₂ K) TF₂).comp (rename (R := K) f).toRingHom) :=
  (IsFractionRing.injective _ _).comp (rename_injective _ hf)

/-- The field map induced by an injective renaming of the indeterminates. -/
def renameFrac (hf : Function.Injective f) : TF₁ →+* TF₂ :=
  IsFractionRing.lift (rename_frac_injective hf)

/-- On polynomials, `renameFrac` is the renaming of variables. -/
theorem renameFrac_algebraMap (hf : Function.Injective f) (p : MvPolynomial V₁ K) :
    renameFrac hf (algebraMap _ TF₁ p) = algebraMap _ TF₂ (rename f p) :=
  IsFractionRing.lift_algebraMap (rename_frac_injective hf) p

variable {F σ : Type*} [Field F]

end Indep

end

end Counting.AnchorColumn
