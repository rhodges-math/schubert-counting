module

public import SchubertCounting.Paper.CountingGenTextPoly
public import Mathlib.Algebra.Central.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Finiteness.Bilinear

/-! # Lemma 5.28: `𝒟_T` is a central division algebra

For a central division algebra `D` of finite dimension over `F` and a finite set `T` of
indeterminates, `𝒟_T = F(T) ⊗_F D`.

* `eq_zero_or_eq_zero_T`: `𝒟_T` has no zero divisors (leading coefficients in `D[T]`).
* `isUnit_T`: every nonzero element is a unit (`𝒟_T` is finite-dimensional over `F(T)`).
* `nontrivial_T`, `isUnit_or_eq_zero_T`: `𝒟_T` is nontrivial and every element is a unit or zero.
* `isCentral_T`: the center of `𝒟_T` is `F(T)`.
* `finrank_T`: `dim_{F(T)} 𝒟_T = dim_F D`.
* `fracT`: `Frac(D[T]) → 𝒟_T`; `fracT_bijective`: `𝒟_T` is the division ring of fractions of
  `D[T]`.
-/

@[expose] public section

namespace Counting.GenText

open TensorProduct MvPolynomial CentralMultivar

noncomputable section

variable {F D T : Type*} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]

local notation "FT" => FractionRing (MvPolynomial T F)
local notation "DT" => FT ⊗[F] D

/-- `𝒟_T` has no zero divisors. -/
theorem eq_zero_or_eq_zero_T {X Y : DT} (h : X * Y = 0) : X = 0 ∨ Y = 0 := by
  obtain ⟨P, f, hf, hX⟩ := exists_evalT_div X
  obtain ⟨Q, g, hg, hY⟩ := exists_evalT_div Y
  have hPQ : evalT F D T (P * Q) = 0 := by
    rw [map_mul, ← hX, ← hY, mul_assoc, ← mul_assoc (centralT F D T f) Y,
      ← centralT_comm Y f, mul_assoc Y, ← mul_assoc X, h, zero_mul]
  rcases mul_eq_zero.mp ((map_eq_zero_iff _ evalT_injective).mp hPQ) with hP | hQ
  · left
    rw [hP, map_zero] at hX
    exact (isUnit_centralT hf).mul_left_eq_zero.mp hX
  · right
    rw [hQ, map_zero] at hY
    exact (isUnit_centralT hg).mul_left_eq_zero.mp hY

/-- `𝒟_T` is nontrivial. -/
theorem nontrivial_T : Nontrivial DT := (evalT_injective (F := F) (D := D) (T := T)).nontrivial

/-- Every nonzero element of `𝒟_T` is a unit: left and right multiplication are injective
`F(T)`-linear endomorphisms of a finite-dimensional space, hence surjective. -/
theorem isUnit_T {X : DT} (hX : X ≠ 0) : IsUnit X := by
  have hl : Function.Injective (LinearMap.mulLeft FT X) := fun a c hac => by
    have h : X * (a - c) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr hac
    rcases eq_zero_or_eq_zero_T h with h | h
    · exact absurd h hX
    · exact sub_eq_zero.mp h
  have hr : Function.Injective (LinearMap.mulRight FT X) := fun a c hac => by
    have h : (a - c) * X = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr hac
    rcases eq_zero_or_eq_zero_T h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hX
  obtain ⟨Y, hY⟩ := LinearMap.injective_iff_surjective.mp hl 1
  obtain ⟨Z, hZ⟩ := LinearMap.injective_iff_surjective.mp hr 1
  rw [LinearMap.mulLeft_apply] at hY
  rw [LinearMap.mulRight_apply] at hZ
  have hZY : Z = Y := by
    calc Z = Z * (X * Y) := by rw [hY, mul_one]
      _ = Y := by rw [← mul_assoc, hZ, one_mul]
  exact ⟨⟨X, Y, hY, hZY ▸ hZ⟩, rfl⟩

/-- Every element of `𝒟_T` is a unit or zero. -/
theorem isUnit_or_eq_zero_T (X : DT) : IsUnit X ∨ X = 0 := by
  by_cases hX : X = 0
  · exact Or.inr hX
  · exact Or.inl (isUnit_T hX)

omit [FiniteDimensional F D] in
/-- If a polynomial `P ∈ D[T]` commutes with every constant, its coefficients lie in the center
`F` of `D`. -/
theorem coeff_mem_bot [Algebra.IsCentral F D] {P : Polys D T}
    (h : ∀ A : D, P * AddMonoidAlgebra.single 0 A = AddMonoidAlgebra.single 0 A * P)
    (α : T →₀ ℕ) : P.coeff α ∈ (⊥ : Subalgebra F D) := by
  apply Algebra.IsCentral.out (K := F)
  rw [Subalgebra.mem_center_iff]
  intro A
  have hα := congrArg (fun Q : Polys D T => Q.coeff α) (h A)
  simp only [AddMonoidAlgebra.coeff_mul_single_zero, AddMonoidAlgebra.coeff_single_zero_mul]
    at hα
  exact hα.symm

omit [FiniteDimensional F D] in
/-- A polynomial in `D[T]` with coefficients in `F` evaluates to a central element `p(T)`. -/
theorem exists_centralT_of_coeff {P : Polys D T}
    (h : ∀ α, P.coeff α ∈ (⊥ : Subalgebra F D)) :
    ∃ p : MvPolynomial T F, evalT F D T P = centralT F D T p := by
  classical
  choose c hc using fun α => Algebra.mem_bot.mp (h α)
  refine ⟨∑ α ∈ P.coeff.support, monomial α (c α), ?_⟩
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  rw [Finsupp.sum, map_sum]
  simp only [centralT, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← hc α, evalT_single_algebraMap, centralT]

/-- The center of `𝒟_T` is `F(T)`. -/
theorem isCentral_T [Algebra.IsCentral F D] : Algebra.IsCentral FT DT := by
  refine ⟨fun x hx => ?_⟩
  rw [Subalgebra.mem_center_iff] at hx
  obtain ⟨P, f, hf, hP⟩ := exists_evalT_div x
  have hcomm (A : D) :
      P * AddMonoidAlgebra.single 0 A = AddMonoidAlgebra.single 0 A * P := by
    apply evalT_injective (F := F)
    rw [evalT_mul_single, evalT_single_mul, ← hP, mul_assoc,
      ← centralT_comm (Algebra.TensorProduct.includeRight A) f, ← mul_assoc,
      ← hx (Algebra.TensorProduct.includeRight A), mul_assoc]
  obtain ⟨p, hp⟩ := exists_centralT_of_coeff (coeff_mem_bot (F := F) hcomm)
  have hf' : algebraMap (MvPolynomial T F) FT f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial T F) FT)).mpr hf
  refine Algebra.mem_bot.mpr
    ⟨algebraMap (MvPolynomial T F) FT p / algebraMap (MvPolynomial T F) FT f, ?_⟩
  apply (isUnit_centralT (D := D) hf).mul_left_injective
  change algebraMap FT DT _ * centralT F D T f = x * centralT F D T f
  rw [hP, hp, centralT, centralT, ← map_mul, div_mul_cancel₀ _ hf']

omit [FiniteDimensional F D] in
/-- `dim_{F(T)} 𝒟_T = dim_F D`. -/
theorem finrank_T : Module.finrank FT DT = Module.finrank F D :=
  Module.finrank_baseChange

section Fraction

variable [Fintype T]

/-- `Frac(D[T]) → 𝒟_T`, extending `D[T] → 𝒟_T`. -/
def fracT : Frac D T →+* DT :=
  CentralMultivar.lift (evalT F D T) fun _ hP =>
    isUnit_T ((map_ne_zero_iff _ evalT_injective).mpr hP)

/-- `Frac(D[T]) → 𝒟_T` extends `D[T] → 𝒟_T`. -/
theorem fracT_ofPoly (P : Polys D T) : fracT (F := F) (ofPoly P) = evalT F D T P :=
  lift_ofPoly _ _ P

/-- `Frac(D[T]) → 𝒟_T` is surjective. -/
theorem fracT_surjective : Function.Surjective (fracT (F := F) (D := D) (T := T)) := by
  intro X
  have : Nontrivial DT := nontrivial_T (F := F) (D := D) (T := T)
  obtain ⟨P, f, hf, h⟩ := exists_evalT_div X
  obtain ⟨Q, hQ⟩ := exists_evalT_eq_centralT (D := D) f
  have hQ0 : (ofPoly Q : Frac D T) ≠ 0 := by
    intro h0
    apply (isUnit_centralT (D := D) hf).ne_zero
    rw [← hQ, ← fracT_ofPoly Q, h0, map_zero]
  refine ⟨ofPoly P * (ofPoly Q)⁻¹, ?_⟩
  have hu : fracT (F := F) (ofPoly Q) * fracT (ofPoly Q)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hQ0, map_one]
  rw [map_mul, fracT_ofPoly, ← h, ← hQ, ← fracT_ofPoly Q, mul_assoc, hu, mul_one]

/-- `Frac(D[T]) → 𝒟_T` is bijective: `𝒟_T` is the division ring of fractions of `D[T]`. -/
theorem fracT_bijective : Function.Bijective (fracT (F := F) (D := D) (T := T)) := by
  have : Nontrivial DT := nontrivial_T (F := F) (D := D) (T := T)
  exact ⟨(fracT (F := F)).injective, fracT_surjective⟩

end Fraction

end

end Counting.GenText
