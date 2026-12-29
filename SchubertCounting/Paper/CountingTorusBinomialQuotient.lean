import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Laurent binomial quotients and quotient group algebras -/

namespace Counting

open MonoidAlgebra

section Quotient

variable {k G ι : Type*} [CommRing k] [CommGroup G]

/-- The ideal of monomial equations with prescribed unit values in a group algebra. -/
noncomputable def monomialBinomialIdeal (g : ι → G) (b : ι → kˣ) : Ideal (MonoidAlgebra k G) :=
  Ideal.span (Set.range fun i =>
    MonoidAlgebra.of k G (g i) - algebraMap k (MonoidAlgebra k G) (b i : k))

/-- Translating by a character identifies the Laurent binomial algebra with the group algebra
of the exponent group modulo the subgroup of the equations. -/
noncomputable def binomialQuotientEquiv (g : ι → G) (χ : G →* kˣ) :
    (MonoidAlgebra k G ⧸ monomialBinomialIdeal g (χ ∘ g)) ≃ₐ[k]
      MonoidAlgebra k (G ⧸ Subgroup.closure (Set.range g)) := by
  let H := Subgroup.closure (Set.range g)
  let I := monomialBinomialIdeal g (χ ∘ g)
  let B := MonoidAlgebra k G ⧸ I
  letI : CommRing B := Ideal.Quotient.commRing I
  let C := MonoidAlgebra k (G ⧸ H)
  let p := Ideal.Quotient.mkₐ k I
  let q := QuotientGroup.mk' H
  let φ : G →* C :=
    ((algebraMap k C).toMonoidHom.comp ((Units.coeHom k).comp χ)) *
      ((MonoidAlgebra.of k _).comp q)
  let F := MonoidAlgebra.lift k C G φ
  have hF (x : G) :
      F (MonoidAlgebra.of k G x) = algebraMap k C (χ x : k) * MonoidAlgebra.of k _ (q x) := by
    dsimp only [F]
    rw [MonoidAlgebra.lift_of]
    rfl
  have hI : I ≤ RingHom.ker (F : MonoidAlgebra k G →+* C) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hq : q (g i) = 1 := (QuotientGroup.eq_one_iff (g i)).mpr
      (Subgroup.subset_closure (Set.mem_range_self i))
    change F (MonoidAlgebra.of k G (g i) - algebraMap k _ (χ (g i) : k)) = 0
    rw [map_sub, hF, hq, map_one, mul_one, F.commutes, sub_self]
  let Fq := Ideal.Quotient.liftₐ I F fun _ hx => hI hx
  have hFq (x : G) :
      Fq (p (MonoidAlgebra.of k G x)) =
        algebraMap k C (χ x : k) * MonoidAlgebra.of k _ (q x) := hF x
  let α : G →* Bˣ := ((p : MonoidAlgebra k G →* B).comp (MonoidAlgebra.of k G)).toHomUnits
  let β : G →* Bˣ := (Units.map (algebraMap k B).toMonoidHom).comp χ
  let η : G →* Bˣ :=
    { toFun := fun x => α x * (β x)⁻¹
      map_one' := by simp
      map_mul' x y := by
        simp only [map_mul, mul_inv_rev]
        ac_rfl }
  have hη : H ≤ MonoidHom.ker η := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    have h : p (MonoidAlgebra.of k G (g i)) = algebraMap k B (χ (g i) : k) := by
      rw [← p.commutes, ← sub_eq_zero, ← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr <| Ideal.subset_span ⟨i, rfl⟩
    have hEq : α (g i) = β (g i) := Units.ext h
    change α (g i) * (β (g i))⁻¹ = 1
    rw [hEq, mul_inv_cancel]
  let ψ : (G ⧸ H) →* B := (Units.coeHom B).comp (QuotientGroup.lift H η hη)
  let J := MonoidAlgebra.lift k B (G ⧸ H) ψ
  have hJ (x : G) :
      J (MonoidAlgebra.of k _ (q x)) =
        p (MonoidAlgebra.of k G x) * algebraMap k B ((χ x)⁻¹ : kˣ) := by
    dsimp only [J]
    rw [MonoidAlgebra.lift_of]
    change (↑(QuotientGroup.lift H η hη (x : G ⧸ H)) : B) = _
    rw [QuotientGroup.lift_mk]
    change (↑(α x * (β x)⁻¹) : B) = _
    rw [Units.val_mul]
    have hβ : ((β x)⁻¹ : Bˣ).val = algebraMap k B ((χ x)⁻¹ : kˣ) := by
      change (((Units.map (algebraMap k B).toMonoidHom (χ x))⁻¹ : Bˣ) : B) = _
      rw [← map_inv]
      rfl
    rw [hβ]
    rfl
  have hCancel (b : kˣ) : (b : k) * (b⁻¹ : kˣ) = 1 := by
    simp
  have hJF : J.comp F = p := by
    apply (MonoidAlgebra.lift k B G).symm.injective
    apply MonoidHom.ext
    intro x
    change J (F (MonoidAlgebra.of k G x)) = p (MonoidAlgebra.of k G x)
    rw [hF, map_mul, J.commutes, hJ, mul_left_comm,
      ← (algebraMap k B).map_mul, hCancel, map_one, mul_one]
  have hFJ : Fq.comp J = AlgHom.id k C := by
    apply (MonoidAlgebra.lift k C (G ⧸ H)).symm.injective
    apply MonoidHom.ext
    intro t
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H t
    change Fq (J (MonoidAlgebra.of k _ (q x))) = MonoidAlgebra.of k _ (q x)
    rw [hJ, map_mul, Fq.commutes, hFq, mul_right_comm,
      ← (algebraMap k C).map_mul, hCancel, map_one, one_mul]
  apply AlgEquiv.ofAlgHom Fq J hFJ
  apply AlgHom.ext
  intro b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact DFunLike.congr_fun hJF x

end Quotient

end Counting
