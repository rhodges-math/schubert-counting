module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchubertCounting.Paper.CountingResidueLocalPresentation
public import SchubertCounting.Paper.CountingResidueRegular

/-! # Finite free local algebras at regular residual zeros -/

@[expose] public section

namespace Counting

open IsLocalRing RingTheory.Sequence TensorProduct

variable {A : Type*} [CommRing A]

/-- Localizing a quotient at a prime is equivalent to quotienting the ambient local
ring by the extended ideal. -/
noncomputable def quotientAtPrimeEquiv (I : Ideal A) (p : Ideal (A ⧸ I)) [p.IsPrime] :
    (Localization.AtPrime (p.comap (Ideal.Quotient.mk I)) ⧸
      I.map (algebraMap A (Localization.AtPrime (p.comap (Ideal.Quotient.mk I))))) ≃ₐ[A ⧸ I]
      Localization.AtPrime p := by
  let B := A ⧸ I
  let q := p.comap (Ideal.Quotient.mk I)
  let Aq := Localization.AtPrime q
  let T := B ⊗[A] Aq
  have hT : IsLocalization (Algebra.algebraMapSubmonoid B q.primeCompl) T :=
    IsLocalization.tensor Aq q.primeCompl
  have hM : Algebra.algebraMapSubmonoid B q.primeCompl = p.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective p
  let _ : IsLocalization p.primeCompl T := hM ▸ hT
  exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Aq I).trans
    (IsLocalization.algEquiv p.primeCompl T (Localization.AtPrime p))

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

/-- At a quasi-finite residual point where the localized reductions form a regular sequence,
the local algebra of the equations is finite free over the valuation ring. -/
theorem valuation_localization_finite_free [Algebra O A] [Algebra.FinitePresentation O A]
    [Module.Flat O A] (f : List A)
    (p : Ideal (A ⧸ Ideal.ofList f)) [p.IsPrime]
    [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : maximalIdeal O ≤ p.comap (algebraMap O (A ⧸ Ideal.ofList f)))
    (hReg :
      let Aq := Localization.AtPrime (p.comap (Ideal.Quotient.mk (Ideal.ofList f)))
      let N := (maximalIdeal O).map (algebraMap O Aq)
      IsWeaklyRegular (Aq ⧸ N)
        ((f.map (algebraMap A Aq)).map (Ideal.Quotient.mk N))) :
    Module.Finite O (Localization.AtPrime p) ∧ Module.Free O (Localization.AtPrime p) := by
  let I := Ideal.ofList f
  let B := A ⧸ I
  let Bp := Localization.AtPrime p
  have hI : I.FG := by
    classical
    refine ⟨f.toFinset, ?_⟩
    congr 1
    ext x
    simp
  let _ : Algebra.FinitePresentation O B := Algebra.FinitePresentation.quotient hI
  let _ : Module.FinitePresentation O Bp := valuationLocalization_finitePresentation v p hp
  let q := p.comap (Ideal.Quotient.mk I)
  let Aq := Localization.AtPrime q
  let f' := f.map (algebraMap A Aq)
  let e₀ := quotientAtPrimeEquiv I p
  let e₁ : (Aq ⧸ Ideal.ofList f') ≃ₐ[Aq] Aq ⧸ I.map (algebraMap A Aq) :=
    Ideal.quotientEquivAlgOfEq Aq (Ideal.map_ofList _ _).symm
  let e₀A := e₀.restrictScalars A
  let e := (e₁.restrictScalars O).trans (e₀A.restrictScalars O)
  let _ : Module.FinitePresentation O (Aq ⧸ Ideal.ofList f') :=
    Module.FinitePresentation.of_equiv e.toLinearEquiv.symm
  let _ : Module.Flat O Aq := Module.Flat.trans O A Aq
  have hFree := regular_residue_quotient_free (R := O) f' hReg
  exact ⟨valuation_localization_finite v p hp, Module.Free.of_equiv' hFree e.toLinearEquiv⟩

end Counting
