import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nilpotent.Lemmas

/-! # Testing affine algebra identities on geometric points -/

namespace Counting

noncomputable section

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

private def algebraicClosurePoint (I : Ideal R) [I.IsMaximal] : R →ₐ[k] AlgebraicClosure k :=
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
  (IsAlgClosed.lift : (R ⧸ I) →ₐ[k] AlgebraicClosure k).comp (Ideal.Quotient.mkₐ k I)

private theorem algebraicClosurePoint_eq_zero_iff (I : Ideal R) [I.IsMaximal] (x : R) :
    algebraicClosurePoint (k := k) I x = 0 ↔ x ∈ I := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (R ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
  let f : (R ⧸ I) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  change f.toRingHom (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [← map_zero f.toRingHom, f.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- In an affine algebra of finite type, a function invertible at all
geometric points is invertible. -/
theorem isUnit_iff_all_algClosure_points_ne_zero (x : R) :
    IsUnit x ↔ ∀ f : R →ₐ[k] AlgebraicClosure k, f x ≠ 0 := by
  refine ⟨fun hx f => (hx.map f).ne_zero, ?_⟩
  intro h
  by_contra hx
  obtain ⟨I, hI, hspan⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (fun e => hx (Ideal.span_singleton_eq_top.mp e))
  let : I.IsMaximal := hI
  exact h (algebraicClosurePoint I)
    ((algebraicClosurePoint_eq_zero_iff I x).mpr (hspan (Ideal.subset_span rfl)))

/-- Two functions in a reduced affine algebra of finite type are equal if they
agree at every geometric point. -/
theorem eq_of_all_algClosure_points [IsReduced R] {x y : R}
    (h : ∀ f : R →ₐ[k] AlgebraicClosure k, f x = f y) : x = y := by
  let : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hJ : x - y ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson]
    refine Ideal.mem_sInf.mpr fun I hI => ?_
    let : I.IsMaximal := hI.2
    exact (algebraicClosurePoint_eq_zero_iff I (x - y)).mp (by
      rw [map_sub, h, sub_self])
  have hNil : x - y ∈ nilradical R := by
    rw [nilradical, Ideal.radical_eq_jacobson]
    exact hJ
  rw [nilradical_eq_zero] at hNil
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hNil)

end

end Counting
