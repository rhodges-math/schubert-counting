module

public import SchubertCounting.Paper.CountingResidueLocalFree

/-! # Localizing the special fiber -/

@[expose] public section

namespace Counting

open IsLocalRing TensorProduct

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {B : Type*} [CommRing B] [Algebra R B]

/-- The ideal defining the special fiber in a local-base algebra. -/
abbrev specialFiberIdeal (B : Type*) [CommRing B] [Algebra R B] : Ideal B :=
  (maximalIdeal R).map (algebraMap R B)

/-- The prime in the special fiber associated to a prime of the original algebra. -/
def specialFiberPrime (p : Ideal B) : Ideal (B ⧸ specialFiberIdeal R B) :=
  p.map (Ideal.Quotient.mk (specialFiberIdeal R B))

/-- A prime above the closed point descends to a prime of the special fiber. -/
theorem specialFiberPrime_isPrime (p : Ideal B) [p.IsPrime]
    (hp : specialFiberIdeal R B ≤ p) : (specialFiberPrime R p).IsPrime := by
  change (p.map (Ideal.Quotient.mk (specialFiberIdeal R B))).IsPrime
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

/-- Base change of the local algebra to the residue field is localization of the special
fiber at the corresponding prime. -/
noncomputable def localSpecialFiberEquiv (p : Ideal B) [p.IsPrime]
    (hp : specialFiberIdeal R B ≤ p) :
    let κ := R ⧸ maximalIdeal R
    let J := specialFiberIdeal R B
    let p' := specialFiberPrime R p
    let _ := specialFiberPrime_isPrime R p hp
    let _ : Algebra κ (B ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    (κ ⊗[R] Localization.AtPrime p) ≃ₐ[κ] Localization.AtPrime p' := by
  let κ := R ⧸ maximalIdeal R
  let J := specialFiberIdeal R B
  let Bp := Localization.AtPrime p
  let p' := specialFiberPrime R p
  let _ := specialFiberPrime_isPrime R p hp
  let _ : Algebra κ (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let Bp' := Localization.AtPrime p'
  have hP : p'.comap (Ideal.Quotient.mk J) = p := by
    change (p.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = p
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hp]
  have hJ : J.map (algebraMap B Bp) = specialFiberIdeal R Bp := by
    change ((maximalIdeal R).map (algebraMap R B)).map (algebraMap B Bp) =
      (maximalIdeal R).map (algebraMap R Bp)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e₁ := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Bp (maximalIdeal R)).symm
  let e₂ := Ideal.quotientEquivAlgOfEq R hJ.symm
  have e₃ := ((quotientAtPrimeEquiv J p').restrictScalars B).restrictScalars R
  let key (q : PrimeSpectrum B) :=
    (Localization.AtPrime q.asIdeal ⧸ J.map
      (algebraMap B (Localization.AtPrime q.asIdeal))) ≃ₐ[R] Bp'
  have hQ : (⟨p'.comap (Ideal.Quotient.mk J), inferInstance⟩ : PrimeSpectrum B) =
      ⟨p, inferInstance⟩ := PrimeSpectrum.ext hP
  have e₄ : key ⟨p, inferInstance⟩ := (congrArg key hQ).mp e₃
  let e : (κ ⊗[R] Bp) ≃ₐ[R] Bp' := (e₁.restrictScalars R).trans (e₂.trans e₄)
  exact e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective

/-- The length of the local ring at a prime of the special fiber. -/
noncomputable def specialFiberLengthAt (p : Ideal B) [p.IsPrime]
    (hp : specialFiberIdeal R B ≤ p) : ℕ :=
  let κ := R ⧸ maximalIdeal R
  let J := specialFiberIdeal R B
  let p' := specialFiberPrime R p
  let _ := specialFiberPrime_isPrime R p hp
  let _ : Algebra κ (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  Module.finrank κ (Localization.AtPrime p')

/-- The length at the special point is the dimension of the residual base change of the
local algebra. -/
theorem localSpecialFiber_finrank (p : Ideal B) [p.IsPrime]
    (hp : specialFiberIdeal R B ≤ p) :
    Module.finrank (R ⧸ maximalIdeal R)
      ((R ⧸ maximalIdeal R) ⊗[R] Localization.AtPrime p) =
        specialFiberLengthAt R p hp :=
  (localSpecialFiberEquiv R p hp).toLinearEquiv.finrank_eq

end Counting
