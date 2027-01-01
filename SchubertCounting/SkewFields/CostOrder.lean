module

public import SchubertCounting.SkewFields.MagnusMap
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Group.Int

/-! # The order on the free group at given costs

Let `F` be the free group on `ι` and `a : ι → ℤ` the costs. The primary value of an
element is `ρ_a(w) = ∑ a_i ab_i(w)`, where `ab_i` is the exponent sum of `U_i`, a homomorphism to
`ℤ`. Elements are compared first by primary value and then in the Magnus order: by the coefficients
of their Magnus expansions at the first monomial where they differ, monomials being ordered by
degree and then dictionary order.

`SkewFields.CostGroup ι a` is `F` with this order. It is a two-sided invariant total order
(`SkewFields.CostGroup.instMulLeftMono`, `SkewFields.CostGroup.instMulRightMono`): multiplying on
either side by a series with constant term one preserves the comparison of Magnus expansions
(`SkewFields.NCSeries.toLexSeries_mul_left_lt`). With all costs zero it is the Magnus order.
-/

@[expose] public section

namespace SkewFields

open NCMonomial

namespace NCSeries

variable {ι : Type*}

/-- A series as a function on monomials, compared lexicographically. -/
def toLexSeries (f : NCSeries ι ℤ) : Lex (NCMonomial ι → ℤ) := toLex fun μ => f.coeff μ.toList

/-- A series is determined by its lexicographic coefficient function. -/
theorem toLexSeries_injective : Function.Injective (toLexSeries (ι := ι)) := fun f g h => by
  ext w
  exact congrFun (congrArg ofLex h) (ofList w)

/-- The constant term of a series, as a monoid homomorphism. -/
def constCoeff : NCSeries ι ℤ →* ℤ where
  toFun f := f.coeff []
  map_one' := by simp [coeff_one]
  map_mul' f g := coeff_mul_nil f g

variable [LinearOrder ι]

/-- Lexicographic comparison of series: `f < g` when the first monomial at which they differ has a
larger coefficient in `g`. -/
theorem toLexSeries_lt_iff {f g : NCSeries ι ℤ} :
    toLexSeries f < toLexSeries g ↔ ∃ μ : NCMonomial ι,
      (∀ ν, ν < μ → (g - f).coeff ν.toList = 0) ∧ 0 < (g - f).coeff μ.toList := by
  change (∃ μ, (∀ ν, ν < μ → _ = _) ∧ _ < _) ↔ _
  simp only [coeff_sub, sub_eq_zero, sub_pos]
  exact exists_congr fun μ => and_congr (forall₂_congr fun ν _ => eq_comm) Iff.rfl

/-- Multiplying on the left by a series with constant term one preserves the comparison. -/
theorem toLexSeries_mul_left_lt {h f g : NCSeries ι ℤ} (hh : h.coeff [] = 1)
    (hfg : toLexSeries f < toLexSeries g) : toLexSeries (h * f) < toLexSeries (h * g) := by
  rw [toLexSeries_lt_iff] at hfg ⊢
  obtain ⟨μ, hlow, hpos⟩ := hfg
  have key : ∀ ν, ν ≤ μ → (h * g - h * f).coeff ν.toList = (g - f).coeff ν.toList := by
    intro ν hν
    rw [← mul_sub]
    exact coeff_mul_left_of_lower hh hlow hν
  exact ⟨μ, fun ν hν => (key ν hν.le).trans (hlow ν hν), (key μ le_rfl).symm ▸ hpos⟩

/-- Multiplying on the right by a series with constant term one preserves the comparison. -/
theorem toLexSeries_mul_right_lt {h f g : NCSeries ι ℤ} (hh : h.coeff [] = 1)
    (hfg : toLexSeries f < toLexSeries g) : toLexSeries (f * h) < toLexSeries (g * h) := by
  rw [toLexSeries_lt_iff] at hfg ⊢
  obtain ⟨μ, hlow, hpos⟩ := hfg
  have key : ∀ ν, ν ≤ μ → (g * h - f * h).coeff ν.toList = (g - f).coeff ν.toList := by
    intro ν hν
    rw [← sub_mul]
    exact coeff_mul_right_of_lower hh hlow hν
  exact ⟨μ, fun ν hν => (key ν hν.le).trans (hlow ν hν), (key μ le_rfl).symm ▸ hpos⟩

end NCSeries

open NCSeries

section Value

variable {ι : Type*}

/-- The primary value `ρ_a`: the homomorphism `F → ℤ` with `U_i ↦ a_i`. -/
def primaryValue (a : ι → ℤ) : FreeGroup ι →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (a i)

/-- The primary value `ρ_a(g) = ∑ a_i ab_i(g)`. -/
def rho (a : ι → ℤ) (g : FreeGroup ι) : ℤ := (primaryValue a g).toAdd

/-- The primary value is additive. -/
theorem rho_mul (a : ι → ℤ) (g h : FreeGroup ι) : rho a (g * h) = rho a g + rho a h := by
  simp [rho]

/-- The primary value of the generator `U_i` is its cost `a_i`. -/
theorem rho_of (a : ι → ℤ) (i : ι) : rho a (FreeGroup.of i) = a i := by
  simp [rho, primaryValue]

end Value

variable {ι : Type*} [LinearOrder ι]

/-- The Magnus expansion of a group element, as a series. -/
def magnusSeries (g : FreeGroup ι) : NCSeries ι ℤ := (magnus g : (NCSeries ι ℤ)ˣ)

/-- The Magnus expansion is multiplicative. -/
theorem magnusSeries_mul (g h : FreeGroup ι) :
    magnusSeries (g * h) = magnusSeries g * magnusSeries h := by
  simp [magnusSeries]

/-- The Magnus expansion is injective. -/
theorem magnusSeries_injective : Function.Injective (magnusSeries (ι := ι)) :=
  fun _ _ h => magnus_injective (Units.ext h)

/-- Every Magnus expansion has constant term one. -/
theorem magnusSeries_coeff_nil (g : FreeGroup ι) : (magnusSeries g).coeff [] = 1 := by
  have : constCoeff.comp ((Units.coeHom (NCSeries ι ℤ)).comp magnus) = 1 :=
    FreeGroup.ext_hom _ _ fun i => by
      simp [magnus_of, magnusUnit, constCoeff, coeff_one, coeff_X]
  exact DFunLike.congr_fun this g

/-- The comparison key of a group element: its primary value, then its Magnus expansion. -/
def costKey (a : ι → ℤ) (g : FreeGroup ι) : Lex (ℤ × Lex (NCMonomial ι → ℤ)) :=
  toLex (rho a g, toLexSeries (magnusSeries g))

/-- Group elements are determined by their comparison keys. -/
theorem costKey_injective (a : ι → ℤ) : Function.Injective (costKey a) := fun g h e => by
  have := congrArg (fun p => (ofLex p).2) e
  exact magnusSeries_injective (toLexSeries_injective this)

variable [WellFoundedLT ι]

/-- The free group on `ι`, ordered at the costs `a`: by primary value, then in the Magnus order. -/
def CostGroup (ι : Type*) (_a : ι → ℤ) := FreeGroup ι

namespace CostGroup

variable {a : ι → ℤ}

/-- The group structure of the free group. -/
instance : Group (CostGroup ι a) := inferInstanceAs (Group (FreeGroup ι))

/-- The identification with the free group. -/
def toFreeGroup : CostGroup ι a ≃* FreeGroup ι := MulEquiv.refl _

/-- The identification of the free group with the ordered group at costs `a`. -/
def ofFreeGroup (a : ι → ℤ) : FreeGroup ι ≃* CostGroup ι a := MulEquiv.refl _

/-- The order at costs `a`: by primary value, then in the Magnus order. -/
noncomputable instance : LinearOrder (CostGroup ι a) :=
  LinearOrder.lift' (fun g => costKey a (toFreeGroup g)) (costKey_injective a)

/-- Comparison at costs `a`: first by primary value, then by the Magnus expansions. -/
theorem lt_iff (g h : CostGroup ι a) : g < h ↔
    rho a (toFreeGroup g) < rho a (toFreeGroup h) ∨
      rho a (toFreeGroup g) = rho a (toFreeGroup h) ∧
        toLexSeries (magnusSeries (toFreeGroup g)) <
          toLexSeries (magnusSeries (toFreeGroup h)) :=
  Prod.Lex.toLex_lt_toLex (x := (rho a (toFreeGroup g), toLexSeries (magnusSeries (toFreeGroup g))))
    (y := (rho a (toFreeGroup h), toLexSeries (magnusSeries (toFreeGroup h))))

/-- The order at costs `a` is invariant under left multiplication. -/
theorem mul_lt_mul_left_of_lt {g h : CostGroup ι a} (k : CostGroup ι a) (hgh : g < h) :
    k * g < k * h := by
  rw [lt_iff] at hgh ⊢
  simp only [map_mul, rho_mul, magnusSeries_mul, add_lt_add_iff_left, add_right_inj]
  rcases hgh with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, toLexSeries_mul_left_lt (magnusSeries_coeff_nil _) h2⟩

/-- The order at costs `a` is invariant under right multiplication. -/
theorem mul_lt_mul_right_of_lt {g h : CostGroup ι a} (k : CostGroup ι a) (hgh : g < h) :
    g * k < h * k := by
  rw [lt_iff] at hgh ⊢
  simp only [map_mul, rho_mul, magnusSeries_mul, add_lt_add_iff_right, add_left_inj]
  rcases hgh with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, toLexSeries_mul_right_lt (magnusSeries_coeff_nil _) h2⟩

/-- The order at costs `a` is invariant under left multiplication. -/
instance instMulLeftMono : MulLeftMono (CostGroup ι a) :=
  ⟨fun k _ _ hgh => hgh.lt_or_eq.elim (fun h => (mul_lt_mul_left_of_lt k h).le)
    (fun h => h ▸ le_rfl)⟩

/-- The order at costs `a` is invariant under right multiplication. -/
instance instMulRightMono : MulRightMono (CostGroup ι a) :=
  ⟨fun k _ _ hgh => hgh.lt_or_eq.elim (fun h => (mul_lt_mul_right_of_lt k h).le)
    (fun h => h ▸ le_rfl)⟩

end CostGroup

end SkewFields
