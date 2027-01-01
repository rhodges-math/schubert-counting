module

public import SchubertCounting.ReductiveGroups.Roots.TypeA.GLnReflections
public import SchubertCounting.ReductiveGroups.Roots.PairAction

/-!
# Coordinate permutations and the general-linear Weyl group

Coordinate permutations act on the already constructed root indices. Their generating
transpositions are exactly the root reflections, so faithfulness identifies both groups.
-/

@[expose] public section

namespace ReductiveGroups.GLn

noncomputable section

open BruhatIntervals.TypeA

universe u
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)

/-- The coordinate permutation action on the general-linear root index set. -/
def coordinateRootAction : Equiv.Perm (Fin n) →* Equiv.Perm (groupData K n).rootIndex :=
  (matrixRootEquiv K n).permCongrHom.toMonoidHom.comp (pairAction (Fin n))

/-- The coordinate-root action sends both coordinate labels to their permutation images. -/
theorem coordinateRootAction_matrixRoot (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    coordinateRootAction K n w (matrixRoot n a b hab) =
      matrixRoot n (w a) (w b) (fun h => hab (w.injective h)) := by
  let p : {p : Fin n × Fin n // p.1 ≠ p.2} := ⟨(a, b), hab⟩
  change matrixRootEquiv K n (pairAction (Fin n) w
    ((matrixRootEquiv K n).symm (matrixRootEquiv K n p))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A coordinate transposition acts as the corresponding root reflection. -/
theorem coordinateRootAction_swap (i j : Fin n) (hij : i ≠ j) :
    coordinateRootAction K n (Equiv.swap i j) =
      (groupData K n).rootSystem.reflectionPerm (matrixRoot n i j hij) := by
  apply Equiv.ext
  intro r
  obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := (matrixRootEquiv K n).surjective r
  change coordinateRootAction K n (Equiv.swap i j) (matrixRoot n a b hab) = _
  rw [coordinateRootAction_matrixRoot]
  exact (matrixRoot_reflection K n i j hij a b hab).symm

/-- The root-index action detects every coordinate permutation, also in dimensions zero
and one. -/
theorem coordinateRootAction_injective : Function.Injective (coordinateRootAction K n) :=
  (matrixRootEquiv K n).permCongrHom.injective.comp (pairAction_injective (Fin n))

/-- Coordinate permutations and Weyl elements have exactly the same root-index actions. -/
theorem coordinateRootAction_range : (coordinateRootAction K n).range =
    (groupData K n).rootSystem.weylGroupToPerm.range := by
  rw [RootPairing.range_weylGroupToPerm, coordinateRootAction, MonoidHom.range_comp,
    pairAction_range, MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext σ
  constructor
  · rintro ⟨ρ, ⟨p, rfl⟩, rfl⟩
    exact ⟨matrixRoot n p.val.1 p.val.2 p.property,
      (coordinateRootAction_swap K n p.val.1 p.val.2 p.property).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨p, rfl⟩ := (matrixRootEquiv K n).surjective r
    refine ⟨pairAction (Fin n) (Equiv.swap p.val.1 p.val.2), ⟨p, rfl⟩, ?_⟩
    exact coordinateRootAction_swap K n p.val.1 p.val.2 p.property

/-- The permutation group is the Weyl group of the general linear group. -/
def permutationWeylEquiv : Equiv.Perm (Fin n) ≃* (groupData K n).weylGroup :=
  ((MonoidHom.ofInjective (coordinateRootAction_injective K n)).trans
    (MulEquiv.subgroupCongr (coordinateRootAction_range K n))).trans
      (MonoidHom.ofInjective (ReductiveGroups.weylGroupToPerm_injective
        (groupData K n).rootBase)).symm

/-- The Weyl equivalence preserves the canonical action on coordinate roots. -/
theorem permutationWeylEquiv_action (w : Equiv.Perm (Fin n)) :
    (groupData K n).rootSystem.weylGroupToPerm (permutationWeylEquiv K n w) =
      coordinateRootAction K n w := by
  simp only [permutationWeylEquiv, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

end

end ReductiveGroups.GLn
