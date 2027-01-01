module

public import SchubertCounting.Paper.CountingResidueFiberLength
public import SchubertCounting.Paper.CountingResiduePoints
public import SchubertCounting.Paper.CountingResidueSpecialFiber

/-! # Multiplicity-preserving lifting for regular residual equations -/

@[expose] public section

namespace Counting

open IsLocalRing RingTheory.Sequence TensorProduct

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring

variable {A : Type*} [CommRing A] [Algebra v.valuationSubring A]

/-- Regularity of the reduced sequence in the ambient local ring at a chosen prime. -/
abbrev RegularResidueEquations (f : List A) (p : Ideal (A ⧸ Ideal.ofList f)) [p.IsPrime] : Prop :=
  let Aq := Localization.AtPrime (p.comap (Ideal.Quotient.mk (Ideal.ofList f)))
  let N := specialFiberIdeal O Aq
  IsWeaklyRegular (Aq ⧸ N) ((f.map (algebraMap A Aq)).map (Ideal.Quotient.mk N))

variable [IsAlgClosed K] [Algebra.FinitePresentation v.valuationSubring A]
  [Module.Flat v.valuationSubring A]

/-- The dimension of the generic local algebra equals the residual multiplicity at a
quasi-finite point where the reduced equations form a regular sequence. -/
theorem local_generic_finrank_eq_special_length (f : List A)
    (p : Ideal (A ⧸ Ideal.ofList f)) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : specialFiberIdeal O (A ⧸ Ideal.ofList f) ≤ p)
    (hReg : RegularResidueEquations v f p) :
    Module.finrank K (K ⊗[O] Localization.AtPrime p) = specialFiberLengthAt O p hp := by
  have hp' := (Ideal.map_le_iff_le_comap.mp hp)
  let _ : Module.Free O (Localization.AtPrime p) :=
    (valuation_localization_finite_free v f p hp' hReg).2
  rw [← localSpecialFiber_finrank O p hp, Module.finrank_baseChange, Module.finrank_baseChange]

/-- A regular residual zero has finitely many integral lifts, whose generic local
multiplicities sum to its residual multiplicity. -/
theorem residue_lift_at_regular_zero (f : List A)
    (p : Ideal (A ⧸ Ideal.ofList f)) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : specialFiberIdeal O (A ⧸ Ideal.ofList f) ≤ p)
    (hReg : RegularResidueEquations v f p) :
    let _ : Module.Finite O (Localization.AtPrime p) :=
      valuation_localization_finite v p (Ideal.map_le_iff_le_comap.mp hp)
    Finite (ResiduePoints O p) ∧
      finiteSchemeLength K (K ⊗[O] Localization.AtPrime p) = specialFiberLengthAt O p hp := by
  let _ : Module.Finite O (Localization.AtPrime p) :=
    valuation_localization_finite v p (Ideal.map_le_iff_le_comap.mp hp)
  let G := K ⊗[O] Localization.AtPrime p
  let _ : IsArtinianRing G := IsArtinianRing.of_finite K G
  let e := (genericLocalPointsEquiv v p).symm.trans (finiteAlgebraPointEquivPrime K G)
  exact ⟨Finite.of_injective e e.injective,
    (finiteSchemeLength_eq_finrank K G).trans
      (local_generic_finrank_eq_special_length v f p hp hReg)⟩

/-- If the generic local algebra is reduced, the exact number of distinct lifts is the
residual multiplicity. -/
theorem residue_lift_regular_card (f : List A)
    (p : Ideal (A ⧸ Ideal.ofList f)) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : specialFiberIdeal O (A ⧸ Ideal.ofList f) ≤ p)
    (hReg : RegularResidueEquations v f p) [IsReduced (K ⊗[O] Localization.AtPrime p)] :
    Nat.card (ResiduePoints O p) = specialFiberLengthAt O p hp := by
  let _ : Module.Finite O (Localization.AtPrime p) :=
    valuation_localization_finite v p (Ideal.map_le_iff_le_comap.mp hp)
  exact (Nat.card_congr (genericLocalPointsEquiv v p).symm).trans
    ((finite_reduced_points_card K _).trans (residue_lift_at_regular_zero v f p hp hReg).2)

/-- A residual point of local length one with regular equations has a unique integral lift. -/
@[instance_reducible]
noncomputable def uniqueResidueLiftOfSimple (f : List A)
    (p : Ideal (A ⧸ Ideal.ofList f)) [p.IsPrime] [Algebra.WeaklyQuasiFiniteAt O p]
    (hp : specialFiberIdeal O (A ⧸ Ideal.ofList f) ≤ p)
    (hReg : RegularResidueEquations v f p) (hOne : specialFiberLengthAt O p hp = 1) :
    Unique (ResiduePoints O p) := by
  let _ : Module.Finite O (Localization.AtPrime p) :=
    valuation_localization_finite v p (Ideal.map_le_iff_le_comap.mp hp)
  let G := K ⊗[O] Localization.AtPrime p
  have hG : Module.finrank K G = 1 :=
    (local_generic_finrank_eq_special_length v f p hp hReg).trans hOne
  let e : K ≃ₐ[K] G := AlgEquiv.ofBijective (Algebra.ofId K G)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hG)
  let P := genericLocalPointsEquiv v p
  refine ⟨⟨P e.symm.toAlgHom⟩, fun x => P.symm.injective ?_⟩
  change P.symm x = P.symm (P e.symm.toAlgHom)
  rw [Equiv.symm_apply_apply]
  apply AlgHom.ext
  intro y
  obtain ⟨a, rfl⟩ := e.surjective y
  have he : e a = algebraMap K G a := e.commutes a
  calc
    (P.symm x) (e a) = a := by
      rw [he]
      exact (P.symm x).commutes a
    _ = e.symm.toAlgHom (e a) := (e.symm_apply_apply a).symm

end Counting
