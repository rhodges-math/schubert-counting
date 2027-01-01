module

public import SchubertCounting.Paper.CountingCentralMultivarOre
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Lemma 5.28: polynomials in central indeterminates

For a field `F`, an `F`-algebra `D` which is a division ring and a set `T` of indeterminates,
`F(T)` is `FractionRing (MvPolynomial T F)` and `𝒟_T` is `F(T) ⊗_F D`.

* `centralT f`: the central element `f(T) ⊗ 1` of `𝒟_T`, for `f ∈ F[T]`.
* `evalT`: the map `D[T] → 𝒟_T`, `A T^α ↦ T^α ⊗ A`.
* `evalT_injective`: it is injective when `D` is finite-dimensional over `F`.
* `exists_evalT_div`: every element of `𝒟_T` is `P/f` with `P ∈ D[T]` and `0 ≠ f ∈ F[T]`.
-/

@[expose] public section

namespace Counting.GenText

open TensorProduct MvPolynomial CentralMultivar

noncomputable section

variable (F D T : Type*) [Field F] [DivisionRing D] [Algebra F D]

local notation "FT" => FractionRing (MvPolynomial T F)
local notation "DT" => FT ⊗[F] D

/-- The central element `f(T) ⊗ 1` of `𝒟_T` for `f ∈ F[T]`. -/
def centralT (f : MvPolynomial T F) : DT :=
  algebraMap FT DT (algebraMap (MvPolynomial T F) FT f)

/-- The map `D[T] → 𝒟_T` sending `A T^α` to `T^α ⊗ A`. -/
def evalT : Polys D T →+* DT :=
  AddMonoidAlgebra.liftNCRingHom
    (Algebra.TensorProduct.includeRight (R := F) (A := FT) (B := D)).toRingHom
    ((algebraMap FT DT).toMonoidHom.comp
      ((algebraMap (MvPolynomial T F) FT).toMonoidHom.comp (monomialOneHom F T)))
    fun x y => show Commute (Algebra.TensorProduct.includeRight x)
      (algebraMap FT DT (algebraMap (MvPolynomial T F) FT (monomialOneHom F T y))) from
        Algebra.commute_algebraMap_right _ _

variable {F D T}

/-- `D[T] → 𝒟_T` sends the monomial `A T^α` to `A · T^α`. -/
theorem evalT_single (α : T →₀ ℕ) (A : D) :
    evalT F D T (AddMonoidAlgebra.single α A) =
      Algebra.TensorProduct.includeRight A * centralT F D T (monomial α 1) := by
  rw [evalT, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

/-- `D[T] → 𝒟_T` sends the monomial `A T^α` to `T^α ⊗ A`. -/
theorem evalT_single_tmul (α : T →₀ ℕ) (A : D) :
    evalT F D T (AddMonoidAlgebra.single α A) =
      algebraMap (MvPolynomial T F) FT (monomial α 1) ⊗ₜ A := by
  rw [evalT_single, centralT, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  rfl

/-- The elements `f(T)` are central in `𝒟_T`. -/
theorem centralT_comm (Z : DT) (f : MvPolynomial T F) :
    Z * centralT F D T f = centralT F D T f * Z :=
  (Algebra.commutes _ Z).symm

/-- The central elements `f(T)` are multiplicative in `f`. -/
theorem centralT_mul (f g : MvPolynomial T F) :
    centralT F D T (f * g) = centralT F D T f * centralT F D T g := by
  rw [centralT, centralT, centralT, map_mul, map_mul]

/-- The central elements `f(T)` are additive in `f`. -/
theorem centralT_add (f g : MvPolynomial T F) :
    centralT F D T (f + g) = centralT F D T f + centralT F D T g := by
  rw [centralT, centralT, centralT, map_add, map_add]

/-- The central element of the constant polynomial `1` is `1`. -/
theorem centralT_one : centralT F D T 1 = 1 := by
  rw [centralT, map_one, map_one]

/-- For `f ≠ 0`, the central element `f(T)` is a unit. -/
theorem isUnit_centralT {f : MvPolynomial T F} (hf : f ≠ 0) : IsUnit (centralT F D T f) := by
  refine (IsUnit.mk0 _ ?_).map (algebraMap FT DT)
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial T F) FT)).mpr hf

/-- `D[T] → 𝒟_T` on a product with a constant `A ∈ D`. -/
theorem evalT_mul_single (P : Polys D T) (A : D) :
    evalT F D T (P * AddMonoidAlgebra.single 0 A) =
      evalT F D T P * Algebra.TensorProduct.includeRight A := by
  rw [map_mul, evalT_single, monomial_zero', MvPolynomial.C_1, centralT_one, mul_one]

/-- `D[T] → 𝒟_T` on a product with a constant `A ∈ D` on the left. -/
theorem evalT_single_mul (P : Polys D T) (A : D) :
    evalT F D T (AddMonoidAlgebra.single 0 A * P) =
      Algebra.TensorProduct.includeRight A * evalT F D T P := by
  rw [map_mul, evalT_single, monomial_zero', MvPolynomial.C_1, centralT_one, mul_one]

/-- `D[T] → 𝒟_T` sends `c T^α` with `c ∈ F` to the central element `(c T^α)(T)`. -/
theorem evalT_single_algebraMap (α : T →₀ ℕ) (c : F) :
    evalT F D T (AddMonoidAlgebra.single α (algebraMap F D c)) =
      centralT F D T (monomial α c) := by
  rw [evalT_single_tmul, Algebra.algebraMap_eq_smul_one c, ← TensorProduct.smul_tmul, centralT,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, Algebra.smul_def,
    IsScalarTower.algebraMap_apply F (MvPolynomial T F) FT, ← map_mul,
    MvPolynomial.algebraMap_eq, C_mul_monomial, mul_one]

/-- Every central polynomial `f(T)` with `f ∈ F[T]` comes from `D[T]`. -/
theorem exists_evalT_eq_centralT (f : MvPolynomial T F) :
    ∃ P : Polys D T, evalT F D T P = centralT F D T f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap F D c), ?_⟩
    rw [evalT_single_algebraMap, monomial_zero']
  | add f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, by rw [map_add, hP, hQ, centralT_add]⟩
  | mul_X f t hf =>
    obtain ⟨P, hP⟩ := hf
    refine ⟨P * AddMonoidAlgebra.single (Finsupp.single t 1) 1, ?_⟩
    rw [map_mul, hP, evalT_single, map_one, one_mul, ← centralT_mul]
    rfl

/-- `X` has the form `P/f` with `P ∈ D[T]` and `0 ≠ f ∈ F[T]`. -/
def IsPolyFracT (X : DT) : Prop :=
  ∃ (P : Polys D T) (f : MvPolynomial T F), f ≠ 0 ∧ X * centralT F D T f = evalT F D T P

/-- Sums of fractions `P/f` are fractions `P/f`. -/
theorem isPolyFracT_add {X Y : DT} (hX : IsPolyFracT X) (hY : IsPolyFracT Y) :
    IsPolyFracT (X + Y) := by
  obtain ⟨P, f, hf, hX⟩ := hX
  obtain ⟨Q, g, hg, hY⟩ := hY
  obtain ⟨F', hF'⟩ := exists_evalT_eq_centralT (D := D) f
  obtain ⟨G', hG'⟩ := exists_evalT_eq_centralT (D := D) g
  refine ⟨P * G' + Q * F', f * g, mul_ne_zero hf hg, ?_⟩
  calc (X + Y) * centralT F D T (f * g)
      = X * centralT F D T f * centralT F D T g + Y * centralT F D T g * centralT F D T f := by
        rw [add_mul, centralT_mul, mul_assoc, mul_assoc, ← centralT_mul, ← centralT_mul,
          mul_comm g f]
    _ = evalT F D T P * evalT F D T G' + evalT F D T Q * evalT F D T F' := by
        rw [hX, hY, hF', hG']
    _ = evalT F D T (P * G' + Q * F') := by rw [map_add, map_mul, map_mul]

/-- `c ⊗ A` is a fraction `P/f`. -/
theorem isPolyFracT_tmul (c : FT) (A : D) : IsPolyFracT (c ⊗ₜ[F] A) := by
  obtain ⟨p, q, hc⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial T F)) c
  have hq : (q : MvPolynomial T F) ≠ 0 := nonZeroDivisors.coe_ne_zero q
  obtain ⟨P', hP'⟩ := exists_evalT_eq_centralT (D := D) p
  refine ⟨P' * AddMonoidAlgebra.single 0 A, q, hq, ?_⟩
  have hspec := IsLocalization.mk'_spec FT p q
  rw [hc] at hspec
  rw [evalT_mul_single, hP', centralT, centralT, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]
  simp only [Algebra.algebraMap_self_apply]
  rw [hspec, mul_one]

/-- Every element of `𝒟_T` is `P/f` with `P ∈ D[T]` and `0 ≠ f ∈ F[T]`. -/
theorem exists_evalT_div (X : DT) : IsPolyFracT X := by
  induction X using TensorProduct.inductionOn with
  | tmul c A => exact isPolyFracT_tmul c A
  | add X Y hX hY => exact isPolyFracT_add hX hY

section Injective

variable [FiniteDimensional F D]

local notation "b" => Module.finBasis F D

variable (F D T) in
/-- The polynomial in `F[T]` formed by the `i`-th coordinates (in the basis `b` of `D`) of the
coefficients of `P ∈ D[T]`. -/
def coordPoly (i : Fin (Module.finrank F D)) (P : Polys D T) : MvPolynomial T F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun A => (b).repr A i) (by simp) P.coeff)

/-- The `i`-th coordinate of `P(T) ∈ 𝒟_T` in the basis `1 ⊗ b` is the coordinate polynomial
evaluated at `T`. -/
theorem repr_evalT (P : Polys D T) (i : Fin (Module.finrank F D)) :
    (Algebra.TensorProduct.basis FT b).repr (evalT F D T P) i =
      algebraMap (MvPolynomial T F) FT (coordPoly F D T i P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero =>
    have h0 : coordPoly F D T i 0 = 0 := by
      apply AddMonoidAlgebra.coeff_injective
      ext α
      simp [coordPoly]
    rw [map_zero, h0, map_zero, map_zero]
    rfl
  | add P Q hP hQ =>
    have hadd : coordPoly F D T i (P + Q) = coordPoly F D T i P + coordPoly F D T i Q := by
      apply AddMonoidAlgebra.coeff_injective
      ext α
      simp [coordPoly]
    rw [map_add, map_add, add_apply, hP, hQ, hadd, map_add]
  | single α A =>
    have hs : coordPoly F D T i (AddMonoidAlgebra.single α A) =
        monomial α ((b).repr A i) := by
      simp only [coordPoly, AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single,
        AddMonoidAlgebra.ofCoeff_single]
      rfl
    rw [evalT_single_tmul, Algebra.TensorProduct.basis_repr_tmul, hs, smul_apply,
      Finsupp.mapRange_apply, smul_eq_mul, IsScalarTower.algebraMap_apply F (MvPolynomial T F) FT,
      ← map_mul, MvPolynomial.algebraMap_eq, mul_comm, MvPolynomial.C_mul_monomial, mul_one]

/-- `D[T] → 𝒟_T` is injective. -/
theorem evalT_injective : Function.Injective (evalT F D T) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply AddMonoidAlgebra.coeff_injective
  ext α
  apply (b).repr.injective
  ext i
  have h := repr_evalT (T := T) P i
  rw [hP, map_zero, zero_apply, eq_comm,
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial T F) FT)] at h
  have h2 := congrArg (fun f : MvPolynomial T F => f.coeff α) h
  simp only [coordPoly] at h2
  change (Finsupp.mapRange (fun A => (b).repr A i) _ P.coeff) α = 0 at h2
  rw [Finsupp.mapRange_apply] at h2
  simp [h2]

end Injective

end

end Counting.GenText
