module

public import SchubertCounting.Paper.CountingTensorExpressionDivisible
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # The domain of rational evaluation at a tensor point

At a fixed tensor substitution, the scalar values admitting an expression
defined at that point form a subring. Rational identity gives a single
evaluation homomorphism on this subring. Central polynomial relations may
therefore be transported whenever their finitely many coefficients belong to
the subring.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {g r a b : ℕ}

local notation "D" => TwoGroupField k (Fin g) (Fin r)
local notation "W" => (Fin b × Fin a)
local notation "M" => Matrix W W K

/-- The two-group field over `k` is a division ring. -/
local instance tensorTwoGroupFieldDivisionRing : DivisionRing D :=
  Subfield.toDivisionRing (TwoGroupField k (Fin g) (Fin r))

variable (X : Fin g → Matrix (Fin a) (Fin a) K) (Y : Fin r → Matrix (Fin b) (Fin b) K)

/-- A scalar expression realizes the same two evaluations at the division-ring point and
at the given tensor point. -/
def tensorScalarRealizes (x : D) (z : M) : Prop :=
  ∃ e : RatExpr k (Fin g ⊕ Fin r),
    e.Eval TwoGroupField.const TwoGroupField.letter x ∧
      e.Eval (algebraMap k M) (tensorLetters X Y) z

variable {X Y}

/-- A realized value is unique. -/
theorem tensorScalarRealizes.unique {x : D} {u v : M}
    (hu : tensorScalarRealizes (k := k) X Y x u) (hv : tensorScalarRealizes (k := k) X Y x v) :
    u = v := by
  obtain ⟨_, he, he'⟩ := hu
  obtain ⟨_, hf, hf'⟩ := hv
  exact twoGroup_rational_identity he hf X Y he' hf'

/-- Constants are realized by their images. -/
theorem tensorScalarRealizes.const (c : k) :
    tensorScalarRealizes (k := k) X Y (TwoGroupField.const c) (algebraMap k M c) :=
  ⟨.const c, .const c, .const c⟩

/-- Zero is realized by zero. -/
theorem tensorScalarRealizes.zero : tensorScalarRealizes (k := k) X Y (Zero.zero : D) 0 := by
  have h := tensorScalarRealizes.const (X := X) (Y := Y) (0 : k)
  rwa [map_zero, map_zero] at h

/-- One is realized by one. -/
theorem tensorScalarRealizes.one : tensorScalarRealizes (k := k) X Y (One.one : D) 1 := by
  have h := tensorScalarRealizes.const (X := X) (Y := Y) (1 : k)
  rwa [map_one, map_one] at h

/-- Realizations are additive. -/
theorem tensorScalarRealizes.add {x y : D} {u v : M}
    (hx : tensorScalarRealizes (k := k) X Y x u) (hy : tensorScalarRealizes (k := k) X Y y v) :
    tensorScalarRealizes (k := k) X Y (x + y) (u + v) := by
  obtain ⟨e, he, he'⟩ := hx
  obtain ⟨f, hf, hf'⟩ := hy
  exact ⟨e.add f, he.add hf, he'.add hf'⟩

/-- Realizations are multiplicative. -/
theorem tensorScalarRealizes.mul {x y : D} {u v : M}
    (hx : tensorScalarRealizes (k := k) X Y x u) (hy : tensorScalarRealizes (k := k) X Y y v) :
    tensorScalarRealizes (k := k) X Y (x * y) (u * v) := by
  obtain ⟨e, he, he'⟩ := hx
  obtain ⟨f, hf, hf'⟩ := hy
  exact ⟨e.mul f, he.mul hf, he'.mul hf'⟩

/-- Negatives are realized by negatives. -/
theorem tensorScalarRealizes.neg {x : D} {u : M} (hx : tensorScalarRealizes (k := k) X Y x u) :
    tensorScalarRealizes (k := k) X Y (-x) (-u) := by
  have h := (tensorScalarRealizes.const (X := X) (Y := Y) (-1 : k)).mul hx
  rwa [map_neg, map_one, neg_one_mul, map_neg, map_one, neg_one_mul] at h

variable (X Y)

/-- The coefficient subring at an ordinary tensor substitution. -/
def tensorRationalDomain (X : Fin g → Matrix (Fin a) (Fin a) K)
    (Y : Fin r → Matrix (Fin b) (Fin b) K) : Subring D where
  carrier := {x | ∃ z, tensorScalarRealizes (k := k) X Y x z}
  zero_mem' := ⟨0, tensorScalarRealizes.zero (k := k)⟩
  one_mem' := ⟨1, tensorScalarRealizes.one (k := k)⟩
  add_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, hu.add hv⟩
  mul_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u * v, hu.mul hv⟩
  neg_mem' := fun ⟨u, hu⟩ => ⟨-u, hu.neg⟩

/-- The rational domain is a ring. -/
instance tensorRationalDomainRing : Ring (tensorRationalDomain (k := k) X Y) :=
  Subring.toRing (tensorRationalDomain (k := k) X Y)

/-- An element lies in the coefficient subring exactly when it realizes some value at the tensor
point. -/
theorem mem_tensorRationalDomain_iff (x : D) :
    x ∈ tensorRationalDomain (k := k) X Y ↔ ∃ z, tensorScalarRealizes (k := k) X Y x z := Iff.rfl

/-- The value at the tensor point of a coefficient in the subring, chosen among its realized
values. -/
def tensorRationalValue (x : tensorRationalDomain (k := k) X Y) : M :=
  ((mem_tensorRationalDomain_iff (k := k) X Y x.val).mp x.property).choose

/-- Every coefficient in the subring realizes its chosen value at the tensor point. -/
theorem realizes_tensorRationalValue (x : tensorRationalDomain (k := k) X Y) :
    tensorScalarRealizes (k := k) X Y x.val (tensorRationalValue (k := k) X Y x) :=
  ((mem_tensorRationalDomain_iff (k := k) X Y x.val).mp x.property).choose_spec

/-- Evaluation is a ring homomorphism defined on all coefficients evaluable at the point. -/
def tensorRationalEval : tensorRationalDomain (k := k) X Y →+* M where
  toFun := tensorRationalValue (k := k) X Y
  map_zero' := by
    let z : tensorRationalDomain (k := k) X Y :=
      ⟨(Zero.zero : D), (tensorRationalDomain (k := k) X Y).zero_mem⟩
    change tensorRationalValue (k := k) X Y z = 0
    exact (realizes_tensorRationalValue (k := k) X Y z).unique (tensorScalarRealizes.zero (k := k))
  map_one' := by
    let z : tensorRationalDomain (k := k) X Y :=
      ⟨(One.one : D), (tensorRationalDomain (k := k) X Y).one_mem⟩
    change tensorRationalValue (k := k) X Y z = 1
    exact (realizes_tensorRationalValue (k := k) X Y z).unique (tensorScalarRealizes.one (k := k))
  map_add' x y := (realizes_tensorRationalValue (k := k) X Y (x + y)).unique
    ((realizes_tensorRationalValue (k := k) X Y x).add
      (realizes_tensorRationalValue (k := k) X Y y))
  map_mul' x y := (realizes_tensorRationalValue (k := k) X Y (x * y)).unique
    ((realizes_tensorRationalValue (k := k) X Y x).mul
      (realizes_tensorRationalValue (k := k) X Y y))

/-- The evaluation realizes each element of the rational domain. -/
theorem tensorRationalEval_spec (x : tensorRationalDomain (k := k) X Y) :
    tensorScalarRealizes (k := k) X Y x.val (tensorRationalEval (k := k) X Y x) := by
  change tensorScalarRealizes (k := k) X Y x.val (tensorRationalValue (k := k) X Y x)
  exact realizes_tensorRationalValue (k := k) X Y x

/-- The evaluation is the unique realized value. -/
theorem tensorRationalEval_eq (x : tensorRationalDomain (k := k) X Y) {z : M}
    (hz : tensorScalarRealizes (k := k) X Y x.val z) : tensorRationalEval (k := k) X Y x = z :=
  (tensorRationalEval_spec (k := k) X Y x).unique hz

/-- A realization gives membership in the domain. -/
theorem tensorRationalDomain_mem {x : D} {z : M} (hz : tensorScalarRealizes (k := k) X Y x z) :
    x ∈ tensorRationalDomain (k := k) X Y :=
  (mem_tensorRationalDomain_iff (k := k) X Y x).2 ⟨z, hz⟩

end

end Counting
