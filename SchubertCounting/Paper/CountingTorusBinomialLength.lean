module

public import SchubertCounting.Paper.CountingTorusBinomialQuotient
public import SchubertCounting.TorusEquations.Count
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Data.Int.Associated
public import Mathlib.Data.Int.NatAbs

/-! # The length of a torus binomial scheme -/

@[expose] public section

namespace Counting

open Matrix TorusEquations

variable {d : ℕ}

/-- The row lattice, written as a subgroup of the multiplicative exponent group. -/
def torusRowSubgroup (A : Matrix (Fin d) (Fin d) ℤ) :
    Subgroup (Multiplicative (Fin d → ℤ)) :=
  Subgroup.closure (Set.range fun i => Multiplicative.ofAdd (A i))

/-- The index of the row lattice is the absolute determinant. -/
theorem torusRowSubgroup_index (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    (torusRowSubgroup A).index = A.det.natAbs := by
  classical
  let N : Submodule ℤ (Fin d → ℤ) := Submodule.span ℤ (Set.range A)
  let H := N.toAddSubgroup
  let b := Pi.basisFun ℤ (Fin d)
  let a : Module.Basis (Fin d) ℤ N :=
    Module.Basis.span (Matrix.linearIndependent_rows_of_det_ne_zero hA)
  have hH : H.toSubgroup = torusRowSubgroup A := by
    change (Submodule.span ℤ (Set.range A)).toAddSubgroup.toSubgroup = torusRowSubgroup A
    rw [Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.toSubgroup_closure]
    rfl
  have hdet : b.det (fun i => (a i : Fin d → ℤ)) = A.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply, b, Pi.basisFun_repr, Matrix.transpose_apply]
    exact congrFun (Module.Basis.coe_span_apply
      (Matrix.linearIndependent_rows_of_det_ne_zero hA) i) j
  calc
    (torusRowSubgroup A).index = H.index := by rw [← hH, AddSubgroup.index_toSubgroup]
    _ = (b.det fun i => (a i : Fin d → ℤ)).natAbs :=
      AddSubgroup.index_eq_natAbs_det b H a
    _ = A.det.natAbs := by rw [hdet]

section Field

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- A full-rank monomial map over an algebraically closed field is surjective,
in all characteristics. -/
theorem monomialMap_surjective_of_det (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    Function.Surjective (monomialMap (M := kˣ) A) := by
  intro b
  obtain ⟨L, R, δ, hδ, -, hLAR⟩ := Matrix.exists_smith_normal_form_of_det_ne_zero A hA
  have hPow (i : Fin d) : ∃ u : kˣ, u ^ δ i = monomialMap (L : Matrix _ _ ℤ) b i := by
    let c := monomialMap (L : Matrix _ _ ℤ) b i
    have hi : 0 < (δ i).toNat := by have := hδ i; omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hi
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zero_pow hi.ne'] at hx
      exact c.ne_zero hx.symm
    refine ⟨Units.mk0 x hx0, Units.ext ?_⟩
    rw [← Int.toNat_of_nonneg (hδ i).le, zpow_natCast]
    exact hx
  choose y hy using hPow
  refine ⟨monomialMap (R : Matrix _ _ ℤ) y, (monomialEquiv (M := kˣ) L).injective ?_⟩
  simp only [monomialEquiv_apply, ← monomialMap_mul, ← Matrix.mul_assoc, hLAR]
  exact funext fun i => (monomialMap_diagonal δ y i).trans (hy i)

/-- A point on the torus defines a character on the integer exponent group. -/
noncomputable def torusExponentChar (t : Fin d → kˣ) :
    Multiplicative (Fin d → ℤ) →* kˣ where
  toFun a := ∏ j, t j ^ a.toAdd j
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

/-- The Laurent coordinate algebra of the equations `x ^ A = b`. -/
abbrev TorusBinomialAlgebra (A : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → kˣ) :=
  MonoidAlgebra k (Multiplicative (Fin d → ℤ)) ⧸
    monomialBinomialIdeal (fun i => Multiplicative.ofAdd (A i)) b

/-- Over an algebraically closed field the binomial algebra is the group algebra of the
exponent group modulo the row lattice. -/
noncomputable def torusBinomialEquiv (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (b : Fin d → kˣ) :
    TorusBinomialAlgebra A b ≃ₐ[k] MonoidAlgebra k (_ ⧸ torusRowSubgroup A) := by
  classical
  let t := (monomialMap_surjective_of_det A hA b).choose
  have ht : monomialMap A t = b := (monomialMap_surjective_of_det A hA b).choose_spec
  let g := fun i => Multiplicative.ofAdd (A i)
  let χ := torusExponentChar t
  have hχ : χ ∘ g = b := ht
  rw [← hχ]
  exact binomialQuotientEquiv g χ

/-- A full-rank torus binomial scheme is finite of length the absolute determinant,
including when the characteristic divides its length. -/
theorem torus_binomial_length (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (b : Fin d → kˣ) :
    Module.Finite k (TorusBinomialAlgebra A b) ∧
      Module.finrank k (TorusBinomialAlgebra A b) = A.det.natAbs := by
  classical
  let G := Multiplicative (Fin d → ℤ) ⧸ torusRowSubgroup A
  have hc : Nat.card G = A.det.natAbs := torusRowSubgroup_index A hA
  let _ : Finite G := Nat.finite_of_card_ne_zero (hc.trans_ne (Int.natAbs_ne_zero.mpr hA))
  let _ : Fintype G := Fintype.ofFinite G
  let e := torusBinomialEquiv A hA b
  let basis := (MonoidAlgebra.basis G k).map e.symm.toLinearEquiv
  refine ⟨Module.Finite.of_basis basis, ?_⟩
  rw [Module.finrank_eq_card_basis basis, ← Nat.card_eq_fintype_card, hc]

/-- The torus binomial scheme is reduced whenever its determinant survives in the field. -/
theorem torus_binomial_reduced (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : (A.det : k) ≠ 0) (b : Fin d → kˣ) : IsReduced (TorusBinomialAlgebra A b) := by
  classical
  have hA' : A.det ≠ 0 := fun h => hA (by simp [h])
  let G := Multiplicative (Fin d → ℤ) ⧸ torusRowSubgroup A
  have hc : Nat.card G = A.det.natAbs := torusRowSubgroup_index A hA'
  let _ : Finite G := Nat.finite_of_card_ne_zero (hc.trans_ne (Int.natAbs_ne_zero.mpr hA'))
  let _ : NeZero (Nat.card G : k) := ⟨by
    rw [hc, ← Int.cast_natCast, Int.natCast_natAbs, abs_eq_max_neg]
    by_cases h : 0 ≤ A.det
    · rwa [max_eq_left (by omega)]
    · rwa [max_eq_right (by omega), Int.cast_neg, neg_ne_zero]⟩
  let e := torusBinomialEquiv A hA' b
  let _ : IsReduced (MonoidAlgebra k G) := inferInstance
  exact ⟨fun x hx => e.injective (by
    rw [map_zero]
    exact IsReduced.eq_zero _ (hx.map e))⟩

/-- A full-rank torus binomial scheme has length the absolute determinant, and it is reduced
when the determinant is nonzero in the coefficient field. -/
theorem torus_binomial_count (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (b : Fin d → kˣ) :
    Module.Finite k (TorusBinomialAlgebra A b) ∧
      Module.finrank k (TorusBinomialAlgebra A b) = A.det.natAbs ∧
      ((A.det : k) ≠ 0 → IsReduced (TorusBinomialAlgebra A b)) :=
  ⟨(torus_binomial_length A hA b).1, (torus_binomial_length A hA b).2,
    fun h => torus_binomial_reduced A h b⟩

end Field

end Counting
