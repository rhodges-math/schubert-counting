module

public import SchubertCounting.Paper.CountingPerturbValued
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The Gauss valuation

Give the entries of `b` value zero with algebraically independent residues. The resulting Gauss
valuation takes the least coefficient value on a polynomial. For a field `K` with an additive
valuation `v` and finitely many variables `σ`, `gaussVal v` is the least value of a coefficient
of a polynomial (`⊤` at `0`). It is a valuation (`gaussVal`): the value of a product is the sum
of the values (Gauss's lemma), proved through the extreme least terms in a monomial order
(`gaussFun_mul`).
-/

@[expose] public section

namespace Counting

open MvPolynomial Finset LinearOrderedAddCommGroupWithTop

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable (v : AddValuation K Γ₀)

/-- The least value of a coefficient of a polynomial (`⊤` for `0`). -/
def gaussFun (f : MvPolynomial σ K) : Γ₀ := f.support.inf fun m => v (f.coeff m)

variable {v}

/-- `a` is at most the Gauss value of `f` iff it is at most the value of every coefficient. -/
theorem le_gaussFun_iff {f : MvPolynomial σ K} {a : Γ₀} :
    a ≤ gaussFun v f ↔ ∀ m, a ≤ v (f.coeff m) := by
  rw [gaussFun, Finset.le_inf_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ f.support
    · exact h m hm
    · rw [notMem_support_iff.1 hm, AddValuation.map_zero]; exact le_top
  · exact fun h m _ => h m

/-- The Gauss value is at most the value of every coefficient. -/
theorem gaussFun_le_coeff (f : MvPolynomial σ K) (m : σ →₀ ℕ) : gaussFun v f ≤ v (f.coeff m) :=
  le_gaussFun_iff.1 le_rfl m

/-- The Gauss value of `0` is `⊤`. -/
theorem gaussFun_zero : gaussFun v (0 : MvPolynomial σ K) = ⊤ := by simp [gaussFun]

/-- The Gauss value is `⊤` exactly at `0`. -/
theorem gaussFun_eq_top_iff {f : MvPolynomial σ K} : gaussFun v f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    ext m
    have := gaussFun_le_coeff (v := v) f m
    rw [h, top_le_iff, AddValuation.top_iff] at this
    simpa using this
  · rintro rfl; exact gaussFun_zero

/-- The least value is attained by a coefficient. -/
theorem exists_coeff_eq_gaussFun {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ m ∈ f.support, v (f.coeff m) = gaussFun v f := by
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_inf f.support (support_nonempty.2 hf)
    fun m => v (f.coeff m)
  exact ⟨m, hm, e.symm⟩

/-- The Gauss value of `1` is `0`. -/
theorem gaussFun_one : gaussFun v (1 : MvPolynomial σ K) = 0 := by
  classical
  refine le_antisymm ?_ ?_
  · have := gaussFun_le_coeff (v := v) (1 : MvPolynomial σ K) 0
    simpa [coeff_one] using this
  · refine le_gaussFun_iff.2 fun m => ?_
    rw [coeff_one]
    split_ifs
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_zero]; exact le_top

/-- The Gauss value of a sum is at least the smaller Gauss value. -/
theorem gaussFun_add (f g : MvPolynomial σ K) :
    min (gaussFun v f) (gaussFun v g) ≤ gaussFun v (f + g) :=
  le_gaussFun_iff.2 fun m => by
    have e : (f + g).coeff m = f.coeff m + g.coeff m := by simp
    rw [e]
    exact AddValuation.map_le_add v ((min_le_left _ _).trans (gaussFun_le_coeff f m))
      ((min_le_right _ _).trans (gaussFun_le_coeff g m))

/-- The Gauss value of a product is at least the sum of the Gauss values. -/
theorem le_gaussFun_mul (f g : MvPolynomial σ K) :
    gaussFun v f + gaussFun v g ≤ gaussFun v (f * g) := by
  classical
  refine le_gaussFun_iff.2 fun m => ?_
  rw [coeff_mul]
  refine AddValuation.map_le_sum v fun x _ => ?_
  rw [AddValuation.map_mul]
  exact add_le_add (gaussFun_le_coeff f _) (gaussFun_le_coeff g _)

/-- A coefficient of value strictly above the least one, compared in a monomial order: if `i`
is the largest exponent of least value, every larger exponent has larger value. -/
theorem lt_of_lt_extreme (o : MonomialOrder σ) {f : MvPolynomial σ K} {i₀ : σ →₀ ℕ}
    (hmax : ∀ i, v (f.coeff i) = gaussFun v f → o.toSyn i ≤ o.toSyn i₀) {i : σ →₀ ℕ}
    (hi : o.toSyn i₀ < o.toSyn i) : gaussFun v f < v (f.coeff i) :=
  lt_of_le_of_ne (gaussFun_le_coeff f i) fun e => absurd (hmax i e.symm) (not_le.2 hi)

/-- **Gauss's lemma for the least coefficient value**: the coefficient of `f g` at the sum of
the largest exponents of least value in `f` and in `g` has value exactly the sum. -/
theorem gaussFun_mul_of_order (o : MonomialOrder σ) (f g : MvPolynomial σ K) :
    gaussFun v (f * g) = gaussFun v f + gaussFun v g := by
  classical
  by_cases hf : f = 0
  · simp [hf, gaussFun_zero]
  by_cases hg : g = 0
  · simp [hg, gaussFun_zero]
  refine le_antisymm ?_ (le_gaussFun_mul f g)
  have hfa : gaussFun v f ≠ ⊤ := fun h => hf (gaussFun_eq_top_iff.1 h)
  have hgb : gaussFun v g ≠ ⊤ := fun h => hg (gaussFun_eq_top_iff.1 h)
  set Sf := f.support.filter fun i => v (f.coeff i) = gaussFun v f
  set Sg := g.support.filter fun i => v (g.coeff i) = gaussFun v g
  have hSf : Sf.Nonempty := by
    obtain ⟨m, hm, e⟩ := exists_coeff_eq_gaussFun (v := v) hf
    exact ⟨m, mem_filter.2 ⟨hm, e⟩⟩
  have hSg : Sg.Nonempty := by
    obtain ⟨m, hm, e⟩ := exists_coeff_eq_gaussFun (v := v) hg
    exact ⟨m, mem_filter.2 ⟨hm, e⟩⟩
  obtain ⟨i₀, hi₀, hi₀max⟩ := Sf.exists_max_image o.toSyn hSf
  obtain ⟨j₀, hj₀, hj₀max⟩ := Sg.exists_max_image o.toSyn hSg
  have hmaxf : ∀ i, v (f.coeff i) = gaussFun v f → o.toSyn i ≤ o.toSyn i₀ := fun i e => by
    refine hi₀max i (mem_filter.2 ⟨?_, e⟩)
    rw [mem_support_iff]; intro h0; rw [h0, AddValuation.map_zero] at e; exact hfa e.symm
  have hmaxg : ∀ j, v (g.coeff j) = gaussFun v g → o.toSyn j ≤ o.toSyn j₀ := fun j e => by
    refine hj₀max j (mem_filter.2 ⟨?_, e⟩)
    rw [mem_support_iff]; intro h0; rw [h0, AddValuation.map_zero] at e; exact hgb e.symm
  have hv₀ : v (f.coeff i₀ * g.coeff j₀) = gaussFun v f + gaussFun v g := by
    rw [AddValuation.map_mul, (mem_filter.1 hi₀).2, (mem_filter.1 hj₀).2]
  have hrest : gaussFun v f + gaussFun v g <
      v (∑ x ∈ (antidiagonal (i₀ + j₀)).erase (i₀, j₀), f.coeff x.1 * g.coeff x.2) := by
    refine AddValuation.map_lt_sum v (add_ne_top.2 ⟨hfa, hgb⟩) fun x hx => ?_
    obtain ⟨hne, hx⟩ := mem_erase.1 hx
    have hsum : x.1 + x.2 = i₀ + j₀ := mem_antidiagonal.1 hx
    have hsyn : o.toSyn x.1 + o.toSyn x.2 = o.toSyn i₀ + o.toSyn j₀ := by
      rw [← map_add, ← map_add, hsum]
    rw [AddValuation.map_mul]
    rcases lt_trichotomy (o.toSyn x.1) (o.toSyn i₀) with h | h | h
    · have hj : o.toSyn j₀ < o.toSyn x.2 := by
        by_contra hle
        have := add_lt_add_of_lt_of_le h (not_lt.1 hle)
        rw [hsyn] at this; exact lt_irrefl _ this
      calc gaussFun v f + gaussFun v g < gaussFun v f + v (g.coeff x.2) :=
            (add_lt_add_iff_right_of_ne_top hfa).2 (lt_of_lt_extreme o hmaxg hj)
        _ ≤ v (f.coeff x.1) + v (g.coeff x.2) := add_le_add_left (gaussFun_le_coeff f _) _
    · exfalso
      have h1 : x.1 = i₀ := o.toSyn.injective h
      have h2 : x.2 = j₀ := by rw [h1] at hsum; exact add_left_cancel hsum
      exact hne (Prod.ext h1 h2)
    · calc gaussFun v f + gaussFun v g < v (f.coeff x.1) + gaussFun v g :=
            (add_lt_add_iff_left_of_ne_top hgb).2 (lt_of_lt_extreme o hmaxf h)
        _ ≤ v (f.coeff x.1) + v (g.coeff x.2) := add_le_add_right (gaussFun_le_coeff g _) _
  have hcoeff : (f * g).coeff (i₀ + j₀) = f.coeff i₀ * g.coeff j₀ +
      ∑ x ∈ (antidiagonal (i₀ + j₀)).erase (i₀, j₀), f.coeff x.1 * g.coeff x.2 := by
    rw [coeff_mul]
    exact (add_sum_erase (antidiagonal (i₀ + j₀)) (fun x => f.coeff x.1 * g.coeff x.2)
      (show (i₀, j₀) ∈ antidiagonal (i₀ + j₀) from mem_antidiagonal.2 rfl)).symm
  have := gaussFun_le_coeff (v := v) (f * g) (i₀ + j₀)
  rwa [hcoeff, AddValuation.map_add_eq_of_lt_left v (hv₀ ▸ hrest), hv₀] at this

variable [Fintype σ]

/-- **Gauss's lemma**: the least coefficient value of a product is the sum of the least
coefficient values. -/
theorem gaussFun_mul (f g : MvPolynomial σ K) :
    gaussFun v (f * g) = gaussFun v f + gaussFun v g := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  exact gaussFun_mul_of_order MonomialOrder.lex f g

variable (v) in
/-- **The Gauss valuation** on polynomials in finitely many variables over a valued field. -/
noncomputable def gaussVal : AddValuation (MvPolynomial σ K) Γ₀ :=
  AddValuation.of (gaussFun v) gaussFun_zero gaussFun_one gaussFun_add gaussFun_mul

/-- The Gauss valuation is given by the least coefficient value. -/
theorem gaussVal_apply (f : MvPolynomial σ K) : gaussVal v f = gaussFun v f := rfl

/-- On constants the Gauss valuation is the valuation of `K`. -/
theorem gaussVal_C (c : K) : gaussVal v (C c : MvPolynomial σ K) = v c := by
  classical
  rw [gaussVal_apply]
  refine le_antisymm ?_ (le_gaussFun_iff.2 fun m => ?_)
  · have := gaussFun_le_coeff (v := v) (C c : MvPolynomial σ K) 0
    rwa [coeff_zero_C] at this
  · rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [AddValuation.map_zero]; exact le_top

/-- A variable has value `0`. -/
theorem gaussVal_X (s : σ) : gaussVal v (X s : MvPolynomial σ K) = 0 := by
  classical
  rw [gaussVal_apply]
  refine le_antisymm ?_ (le_gaussFun_iff.2 fun m => ?_)
  · have := gaussFun_le_coeff (v := v) (X s : MvPolynomial σ K) (Finsupp.single s 1)
    simpa using this
  · rw [coeff_X]
    split_ifs
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_zero]; exact le_top

end Counting
