module

public import SchubertCounting.ReductiveGroups.Lie.Roots.RootAdjointRepresentation
public import SchubertCounting.ReductiveGroups.Lie.Exponential.NilpotentOneParameterSubgroup
public import SchubertCounting.ReductiveGroups.Lie.Roots.CanonicalBooleanActorsCommute
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Root Product Conjugation

Ordered root-adjoint products as conjugation by units. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- The equality is

```lean
Commute (associativeExponential (K := K) x)
      (associativeExponential (K := K) y)
```
-/
theorem associativeExponential_commute {x y : A}
    (hx : IsNilpotent x) (hy : IsNilpotent y) (hxy : Commute x y) :
    Commute (associativeExponential (K := K) x)
      (associativeExponential (K := K) y) := by
  let : Algebra ℚ K := (Rat.castHom K).toAlgebra
  let : Module ℚ A := Module.compHom A (algebraMap ℚ K)
  change IsNilpotent.exp x * IsNilpotent.exp y =
    IsNilpotent.exp y * IsNilpotent.exp x
  rw [← IsNilpotent.exp_add_of_commute hxy hx hy,
    ← IsNilpotent.exp_add_of_commute hxy.symm hy hx, add_comm]

/-- For these parameters,

```lean
Commute (nilpotentExponentialUnit x hx t) (nilpotentExponentialUnit y hy s)
```
-/
theorem nilpotentExponentialUnit_commute {x y : A}
    (hx : IsNilpotent x) (hy : IsNilpotent y) (hxy : Commute x y) (t s : K) :
    Commute (nilpotentExponentialUnit x hx t) (nilpotentExponentialUnit y hy s) := by
  apply Units.ext
  exact associativeExponential_commute (hx.smul t) (hy.smul s)
    ((hxy.smul_left t).smul_right s)

section Ordered
variable {V ι : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Intertwining every factor with conjugation intertwines the ordered product.
Neither factor commutation nor injectivity of the representation is needed. -/
theorem ordered_conjugation_intertwining
    (f : V →ₗ[K] A) (F : ι → Module.End K V) (u : ι → Aˣ)
    (h : ∀ i y, f (F i y) = (u i : A) * f y * ((u i)⁻¹ : Aˣ))
    (l : List ι) (y : V) :
    f ((l.map F).prod y) =
      ((l.map u).prod : A) * f y * (((l.map u).prod)⁻¹ : Aˣ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [h, ih]
    simp only [mul_inv_rev, Units.val_mul]
    simp only [mul_assoc]

end Ordered

variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsAlgClosed K] [FiniteDimensional K A]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

variable [LieAlgebra.IsKilling K L]

end ReductiveGroups
