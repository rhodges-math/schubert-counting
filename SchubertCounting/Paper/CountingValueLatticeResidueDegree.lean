module

public import SchubertCounting.Paper.CountingResidueAlgebraic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # The degree of the canonical residue-field extension -/

@[expose] public section

namespace Counting

open IsLocalRing

variable {k K G : Type*} [Field k] [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero G]

/-- The valuation ring of an intermediate field for the restricted valuation. -/
abbrev intermediateValuationRing (v : Valuation K G) (F : IntermediateField k K) :=
  (v.comap (algebraMap F K)).valuationSubring

/-- The inclusion of valuation rings induced by an inclusion `F ≤ E` of intermediate fields. -/
def intermediateValuationInclusion (v : Valuation K G)
    {F E : IntermediateField k K} (h : F ≤ E) :
    intermediateValuationRing v F →+* intermediateValuationRing v E :=
  RingHom.codRestrict
    ((IntermediateField.inclusion h).toRingHom.comp
      (intermediateValuationRing v F).toSubring.subtype)
    (intermediateValuationRing v E).toSubring (fun x => x.property)

/-- The inclusion of valuation rings of nested intermediate fields is a local homomorphism. -/
instance intermediateInclusion_isLocalHom (v : Valuation K G)
    {F E : IntermediateField k K} (h : F ≤ E) :
    IsLocalHom (intermediateValuationInclusion v h) := by
  constructor
  intro x hx
  by_contra hn
  have hlt := (v.comap (algebraMap F K)).mem_maximalIdeal_iff.mp
    (show x ∈ maximalIdeal (intermediateValuationRing v F) from hn)
  have he : intermediateValuationInclusion v h x ∈ maximalIdeal (intermediateValuationRing v E) :=
    (v.comap (algebraMap E K)).mem_maximalIdeal_iff.mpr hlt
  exact he hx

/-- The residue map induced by inclusion of two valued intermediate fields. -/
noncomputable def intermediateResidueInclusion (v : Valuation K G)
    {F E : IntermediateField k K} (h : F ≤ E) :
    ResidueField (intermediateValuationRing v F) →+* ResidueField (intermediateValuationRing v E) :=
  ResidueField.map (intermediateValuationInclusion v h)

/-- The residue degree for the canonical inclusion of residue fields. -/
noncomputable def intermediateResidueDegree (v : Valuation K G)
    {F E : IntermediateField k K} (h : F ≤ E) : ℕ :=
  let r := intermediateResidueInclusion v h
  let : Algebra (ResidueField (intermediateValuationRing v F))
      (ResidueField (intermediateValuationRing v E)) := r.toAlgebra
  Module.finrank (ResidueField (intermediateValuationRing v F))
    (ResidueField (intermediateValuationRing v E))

private def intermediateValuationConst (v : Valuation K G)
    (hConst : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) (F : IntermediateField k K) :
    k →+* intermediateValuationRing v F :=
  (algebraMap k F).codRestrict (intermediateValuationRing v F).toSubring fun c => by
    change v (algebraMap F K (algebraMap k F c)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    by_cases hc : c = 0
    · simp [hc]
    · rw [hConst c hc]

variable {Γ ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [IsAlgClosed k] [Fintype ι]

/-- The natural residue-field inclusion has degree one when constants account
for all residues of an algebraic extension of the independently valued field. -/
theorem intermediateResidueDegree_eq_one
    (ν : AddValuation K (WithTop Γ)) (r : ι → K)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) K]
    (hr : ∀ i, r i ≠ 0) (hc : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hI : LinearIndependent ℚ (fun i => val0 ν (r i)))
    {F E : IntermediateField k K} (h : F ≤ E) :
    intermediateResidueDegree ν.toValuation h = 1 := by
  let v := ν.toValuation
  have hConst (c : k) (hn : c ≠ 0) : v (algebraMap k K c) = 1 := hc c hn
  let C (M : IntermediateField k K) := intermediateValuationConst v hConst M
  let e (M : IntermediateField k K) := independentlyValuedIntermediateResidue ν r hr hc hI M
  have he (M : IntermediateField k K) (c : k) :
      e M c = residue (intermediateValuationRing v M) (C M c) := rfl
  let g := intermediateResidueInclusion v h
  have hComm (c : k) : g (e F c) = e E c := by
    rw [he, he]
    change ResidueField.map (intermediateValuationInclusion v h)
      (residue (intermediateValuationRing v F) (C F c)) =
        residue (intermediateValuationRing v E) (C E c)
    rw [ResidueField.map_residue]
    congr 1
  have hg : Function.Surjective g := fun y => by
    obtain ⟨c, rfl⟩ := (e E).surjective y
    exact ⟨e F c, hComm c⟩
  let : Algebra (ResidueField (intermediateValuationRing v F))
      (ResidueField (intermediateValuationRing v E)) := g.toAlgebra
  exact Module.finrank_of_bijective_algebraMap ⟨g.injective, hg⟩

end Counting

