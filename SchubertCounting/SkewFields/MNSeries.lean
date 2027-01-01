module

public import SchubertCounting.SkewFields.BiOrder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.DSimpPercent

/-! # Malcev–Neumann series: the additive structure

For a totally ordered set `G` and coefficients `R`, `SkewFields.MNSeries G R` is the set of
functions `G → R` with well-ordered support. When `G` is a group with a two-sided
invariant order, these are the Malcev–Neumann series `R((G))`; the product is in `MNSeriesMul.lean`.

This file gives the additive group, the scalar actions, and the monomials `single g r`. It also
proves an interchange rule for finite double sums used for the product.
-/

@[expose] public section

namespace SkewFields

open Set Function

/-- Series on the ordered set `G` with coefficients in `R` and well-ordered support. -/
@[ext]
structure MNSeries (G : Type*) (R : Type*) [LinearOrder G] [Zero R] where
  /-- The coefficient of a series at a group element. -/
  coeff : G → R
  isPWO_support' : (support coeff).IsPWO

namespace MNSeries

variable {G R : Type*} [LinearOrder G]

section Zero

variable [Zero R]

/-- The support of a series is well ordered. -/
theorem isPWO_support (f : MNSeries G R) : (support f.coeff).IsPWO := f.isPWO_support'

/-- The coefficient map is injective. -/
theorem coeff_injective : Injective (coeff : MNSeries G R → G → R) :=
  fun _ _ h => MNSeries.ext h

/-- The zero series. -/
instance : Zero (MNSeries G R) := ⟨⟨0, by simp⟩⟩

/-- The zero series has zero coefficients. -/
@[simp] theorem coeff_zero (g : G) : (0 : MNSeries G R).coeff g = 0 := rfl

/-- The series with the single term `r` at `g`. -/
def single (g : G) (r : R) : MNSeries G R :=
  ⟨Pi.single g r, (Set.finite_singleton g).isPWO.mono (Pi.support_single_subset)⟩

/-- The coefficients of a single term. -/
theorem coeff_single (g : G) (r : R) (a : G) :
    (single g r).coeff a = if a = g then r else 0 := by
  simp [single, Pi.single_apply]

/-- The coefficient of a single term at its element. -/
@[simp] theorem coeff_single_same (g : G) (r : R) : (single g r).coeff g = r := by
  simp [coeff_single]

/-- The coefficients of a single term vanish away from its element. -/
theorem coeff_single_of_ne {g a : G} (r : R) (h : a ≠ g) : (single g r).coeff a = 0 := by
  simp [coeff_single, h]

/-- A single term with coefficient zero is the zero series. -/
@[simp] theorem single_zero (g : G) : single g (0 : R) = 0 := by
  ext a; simp [coeff_single]

/-- Series over a nonempty set with nontrivial coefficients form a nontrivial type. -/
instance [Nonempty G] [Nontrivial R] : Nontrivial (MNSeries G R) := by
  obtain ⟨g⟩ := ‹Nonempty G›
  obtain ⟨r, hr⟩ := exists_ne (0 : R)
  exact ⟨⟨single g r, 0, fun h => hr (by simpa using congrArg (coeff · g) h)⟩⟩

end Zero

section Additive

variable [AddCommGroup R]

/-- Coefficientwise addition. -/
instance : Add (MNSeries G R) :=
  ⟨fun f g => ⟨f.coeff + g.coeff,
    (f.isPWO_support.union g.isPWO_support).mono (support_add _ _)⟩⟩

/-- Coefficientwise negation. -/
instance : Neg (MNSeries G R) :=
  ⟨fun f => ⟨-f.coeff, f.isPWO_support.mono fun x hx => by simpa using hx⟩⟩

/-- Coefficientwise subtraction. -/
instance : Sub (MNSeries G R) :=
  ⟨fun f g => ⟨f.coeff - g.coeff,
    (f.isPWO_support.union g.isPWO_support).mono (support_sub _ _)⟩⟩

/-- Coefficientwise scalar multiplication. -/
instance {S : Type*} [SMulZeroClass S R] : SMul S (MNSeries G R) :=
  ⟨fun c f => ⟨c • f.coeff, f.isPWO_support.mono (support_const_smul_subset c _)⟩⟩

/-- Coefficients of a sum. -/
@[simp] theorem coeff_add (f g : MNSeries G R) (a : G) : (f + g).coeff a = f.coeff a + g.coeff a :=
  rfl

/-- Coefficients of a negation. -/
@[simp] theorem coeff_neg (f : MNSeries G R) (a : G) : (-f).coeff a = -f.coeff a := rfl

/-- Coefficients of a difference. -/
@[simp] theorem coeff_sub (f g : MNSeries G R) (a : G) : (f - g).coeff a = f.coeff a - g.coeff a :=
  rfl

/-- Coefficients of a scalar multiple. -/
@[simp] theorem coeff_smul {S : Type*} [SMulZeroClass S R] (c : S) (f : MNSeries G R) (a : G) :
    (c • f).coeff a = c • f.coeff a := rfl

/-- Series form an additive commutative group under coefficientwise addition. -/
instance : AddCommGroup (MNSeries G R) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The coefficient at `a` as an additive homomorphism. -/
def coeffHom (a : G) : MNSeries G R →+ R where
  toFun f := f.coeff a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Single terms are additive in the coefficient. -/
theorem single_add (g : G) (r s : R) : single g (r + s) = single g r + single g s := by
  ext a; simp [coeff_single]; split_ifs <;> simp

end Additive

section Module

variable {S : Type*} [Semiring S] [AddCommGroup R] [Module S R]

/-- Series form a module under coefficientwise scalar multiplication. -/
instance : Module S (MNSeries G R) :=
  coeff_injective.module S ⟨⟨coeff, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => rfl)

end Module

end MNSeries

/-- Interchange of two finite sums: if the function of two variables has finite support, the
two iterated sums agree. -/
theorem finsum_comm_of_finite {α β M : Type*} [AddCommMonoid M] (f : α → β → M)
    (h : (support (uncurry f)).Finite) :
    ∑ᶠ a, ∑ᶠ b, f a b = ∑ᶠ b, ∑ᶠ a, f a b := by
  have h₁ := finsum_curry (uncurry f) h
  have h' : (support (uncurry fun b a => f a b)).Finite := by
    refine (h.image Prod.swap).subset ?_
    rintro ⟨b, a⟩ hx
    exact ⟨(a, b), hx, rfl⟩
  have h₂ := finsum_curry _ h'
  simp only [uncurry_apply_pair] at h₁ h₂
  rw [← h₁, ← h₂, ← finsum_comp_equiv (Equiv.prodComm α β)]
  rfl

/-- A finite set of pairs: if the second coordinates lie in a finite set and, for each of them,
the first coordinates lie in a finite set, then the pairs form a finite set. -/
theorem finite_of_fibers {α β : Type*} {s : Set (α × β)} {t : Set β} (ht : t.Finite)
    {u : β → Set α} (hu : ∀ b ∈ t, (u b).Finite) (hs : ∀ p ∈ s, p.2 ∈ t ∧ p.1 ∈ u p.2) :
    s.Finite := by
  refine (ht.biUnion fun b hb => Set.Finite.prod (hu b hb) (finite_singleton b)).subset ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hs p hp
  exact mem_biUnion h1 ⟨h2, rfl⟩

/-- A finite sum over the natural numbers, shifted by one. -/
theorem finsum_nat_succ {M : Type*} [AddCommGroup M] (g : ℕ → M) (hg : (support g).Finite) :
    ∑ᶠ j, g (j + 1) = ∑ᶠ j, g j - g 0 := by
  obtain ⟨N, hN⟩ := hg.bddAbove
  have h₁ : support g ⊆ (Finset.range (N + 1) : Set ℕ) := fun j hj => by
    simp only [Finset.coe_range, mem_Iio]; exact Nat.lt_succ_of_le (hN hj)
  have h₂ : support (fun j => g (j + 1)) ⊆ (Finset.range (N + 1) : Set ℕ) := fun j hj => by
    simp only [Finset.coe_range, mem_Iio]
    exact Nat.lt_succ_of_le (Nat.le_of_succ_le (hN hj))
  have hN1 : g (N + 1) = 0 := by
    by_contra h
    exact absurd (hN h) (by omega)
  rw [finsum_eq_sum_of_support_subset _ h₁, finsum_eq_sum_of_support_subset _ h₂,
    Finset.sum_range_succ' g, Finset.sum_range_succ (fun j => g (j + 1)), hN1]
  simp

end SkewFields
