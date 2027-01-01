module

public import SchubertCounting.Paper.CountingResidueCount
public import SchubertCounting.Paper.CountingSchubertTransverseReduced

/-! # Reducedness on the generic side of an integral localization -/

@[expose] public section

namespace Counting

open IsLocalRing TensorProduct

universe u

variable {K : Type u} {Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

variable {B : Type*} [CommRing B] [Algebra v.valuationSubring B]

/-- A finite localization has reduced generic fiber when all integral points of the
original algebra have at most one lift over the fraction field's dual numbers. -/
theorem generic_local_isReduced_of_dual_lifts (p : Ideal B) [p.IsPrime]
    [Module.Finite O (Localization.AtPrime p)]
    (hRigidity : ∀ f : B →ₐ[O] O, Subsingleton {g : B →ₐ[O] DualNumber K //
      ((TrivSqZeroExt.fstHom K K K).restrictScalars O).comp g = (Algebra.ofId O K).comp f}) :
    IsReduced (K ⊗[O] Localization.AtPrime p) := by
  let C := Localization.AtPrime p
  let G := K ⊗[O] C
  let j : B →ₐ[O] C := IsScalarTower.toAlgHom O B C
  let restriction (S : Type u) [CommRing S] [Algebra K S] [Algebra O S] [IsScalarTower O K S] :
      (G →ₐ[K] S) ≃ (C →ₐ[O] S) := (AlgHom.liftEquiv O K C S).symm
  let ρ := TrivSqZeroExt.fstHom K K K
  apply finite_isReduced_of_unique_dual_lifts (K := K)
  intro f
  let fO := (genericLocalPointsEquiv v p f).val
  have hBase : (Algebra.ofId O K).comp fO = (restriction K f).comp j := by
    apply AlgHom.ext
    intro b
    rfl
  let _ := hRigidity fO
  refine ⟨fun g h => Subtype.ext ?_⟩
  apply (restriction (DualNumber K)).injective
  have hEqual : (restriction (DualNumber K) g.val).comp j =
      (restriction (DualNumber K) h.val).comp j := by
    let lift (l : {g : G →ₐ[K] DualNumber K // ρ.comp g = f}) :
        {g : B →ₐ[O] DualNumber K // (ρ.restrictScalars O).comp g = (Algebra.ofId O K).comp fO} :=
      ⟨(restriction (DualNumber K) l.val).comp j, by
        rw [hBase]
        apply AlgHom.ext
        intro b
        exact DFunLike.congr_fun l.property (Algebra.TensorProduct.includeRight (j b))⟩
    exact congrArg Subtype.val (Subsingleton.elim (lift g) (lift h))
  apply IsLocalization.algHom_ext p.primeCompl
  exact hEqual

/-- Finite special fibers supply the finiteness of the localizations needed for the
dual-number criterion. -/
theorem generic_special_isReduced_of_dual_lifts [Algebra.FiniteType O B]
    (p : Ideal B) [p.IsPrime] (hp : specialFiberIdeal O B ≤ p)
    (hFinite :
      let J := specialFiberIdeal O B
      let _ : Algebra (ResidueField O) (B ⧸ J) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.Finite (ResidueField O) (B ⧸ J))
    (hRigidity : ∀ f : B →ₐ[O] O, Subsingleton {g : B →ₐ[O] DualNumber K //
      ((TrivSqZeroExt.fstHom K K K).restrictScalars O).comp g = (Algebra.ofId O K).comp f}) :
    IsReduced (K ⊗[O] Localization.AtPrime p) := by
  let _ : Algebra.QuasiFiniteAt O p := quasiFiniteAt_of_finite_special O p hp hFinite
  let _ : Module.Finite O (Localization.AtPrime p) :=
    valuation_localization_finite v p (Ideal.map_le_iff_le_comap.mp hp)
  exact generic_local_isReduced_of_dual_lifts v p hRigidity

end Counting
