module

public import SchubertCounting.Paper.CountingTensorRationalDomain

/-! # Common generic points for finite polynomial families

Lift finitely many coefficient supports through the tensor evaluation subring.
Every nonzero coefficient maps to a unit at all multiples of fixed positive
factor sizes. Polynomial identities lift through the injective inclusion.
-/

@[expose] public section

namespace Counting

open SkewFields

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {g r a b : ℕ} {T : Type*} [AddMonoid T]

local notation "D" => TwoGroupField k (Fin g) (Fin r)
local notation "W" => (Fin b × Fin a)
local notation "M" => Matrix W W K

variable (X : Fin g → Matrix (Fin a) (Fin a) K) (Y : Fin r → Matrix (Fin b) (Fin b) K)

local notation "V" => tensorRationalDomain (k := k) X Y

/-- Include polynomials over the defined coefficients into the original coefficient ring. -/
def tensorPolynomialIncl : AddMonoidAlgebra V T →+* AddMonoidAlgebra D T :=
  AddMonoidAlgebra.mapRingHom T (V).subtype

/-- Evaluate each polynomial coefficient at the fixed tensor substitution. -/
def tensorPolynomialEval : AddMonoidAlgebra V T →+* AddMonoidAlgebra M T :=
  AddMonoidAlgebra.mapRingHom T (tensorRationalEval (k := k) X Y)

/-- Lift a finite-support polynomial whose coefficients are all defined at the point. -/
def tensorPolynomialLift (p : AddMonoidAlgebra D T) (hp : ∀ d, p.coeff d ∈ V) :
    AddMonoidAlgebra V T :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset p.coeff.support (fun d => ⟨p.coeff d, hp d⟩)
      (fun _ hd => Finsupp.mem_support_iff.mpr fun h => hd (Subtype.ext h))

omit [AddMonoid T] in
/-- The coefficients of a lifted polynomial. -/
@[simp] theorem tensorPolynomialLift_coeff (p : AddMonoidAlgebra D T) (hp : ∀ d, p.coeff d ∈ V)
    (d : T) : (tensorPolynomialLift (k := k) X Y p hp).coeff d = ⟨p.coeff d, hp d⟩ := rfl

/-- Including a lifted polynomial recovers it. -/
@[simp] theorem tensorPolynomialIncl_lift (p : AddMonoidAlgebra D T) (hp : ∀ d, p.coeff d ∈ V) :
    tensorPolynomialIncl (k := k) X Y (tensorPolynomialLift (k := k) X Y p hp) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  rw [tensorPolynomialIncl, AddMonoidAlgebra.coeff_mapRingHom, tensorPolynomialLift_coeff]
  rfl

/-- A polynomial realization consists of defined coefficients, all nonzero ones evaluating
to invertible matrices. -/
structure FullTensorPolynomial (p : AddMonoidAlgebra D T) where
  /-- The polynomial with defined coefficients that realizes `p`. -/
  lifted : AddMonoidAlgebra V T
  inclusion : tensorPolynomialIncl (k := k) X Y lifted = p
  full : ∀ d ∈ p.coeff.support, IsUnit ((tensorPolynomialEval (k := k) X Y lifted).coeff d)

/-- The evaluation of a full tensor polynomial vanishes outside the support. -/
theorem FullTensorPolynomial.coeff_eq_zero_of_notMem
    {p : AddMonoidAlgebra D T} (A : FullTensorPolynomial X Y p) {d : T}
    (hd : d ∉ p.coeff.support) : (tensorPolynomialEval (k := k) X Y A.lifted).coeff d = 0 := by
  have hz : (tensorPolynomialIncl (k := k) X Y A.lifted).coeff d = p.coeff d :=
    congrArg (fun z : AddMonoidAlgebra D T => z.coeff d) A.inclusion
  rw [tensorPolynomialIncl, AddMonoidAlgebra.coeff_mapRingHom,
    Finsupp.notMem_support_iff.mp hd] at hz
  have hz' : A.lifted.coeff d = (⟨0, (V).zero_mem⟩ : V) := Subtype.ext hz
  rw [tensorPolynomialEval, AddMonoidAlgebra.coeff_mapRingHom, hz']
  exact map_zero _

section Generic

variable [Finite k]

/-- The first tuple of independent tensor coordinates, as matrices over the function field. -/
def tensorGenericFirst (k : Type) [Field k] (g r a b : ℕ) (i : Fin g) :
    Matrix (Fin a) (Fin a) (TensorGenField k (Fin g) (Fin r) a b) :=
  (tensorPolyFirst k (Fin g) (Fin r) a b i).map (algebraMap _ _)

/-- The second tuple of independent tensor coordinates over the same function field. -/
def tensorGenericSecond (k : Type) [Field k] (g r a b : ℕ) (i : Fin r) :
    Matrix (Fin b) (Fin b) (TensorGenField k (Fin g) (Fin r) a b) :=
  (tensorPolySecond k (Fin g) (Fin r) a b i).map (algebraMap _ _)

end Generic

end

end Counting
