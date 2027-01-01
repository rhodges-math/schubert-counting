module

public import SchubertCounting.ReductiveGroups.Roots.Inversions.InversionCone
public import SchubertCounting.ReductiveGroups.RootClosure.Equivariance

/-!
# Weyl transport of inversion cones

The image `a • IL(d)` under Mathlib's Weyl action inherits
integral-cone closure and independence. Applying the inverse action reduces
the cone assertion to the prescribed-partial-sum proof in `InversionCone`.

Positivity of the transported image under length additivity is
`Roots/InversionProduct.lean`; the comparison with the root characters of a
reductive group is `Groups/BorelRootSystemBridge.lean`.
-/

@[expose] public section

noncomputable section

namespace ReductiveGroups

open scoped BigOperators

variable {ι R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- The Weyl action expressed as its existing weight-space linear equivalence. -/
def weylRootLinearEquiv (a : P.weylGroup) : M ≃ₗ[R] M :=
  RootPairing.Equiv.weightHom P a.val

/-- The equality is

```lean
weylRootLinearEquiv a β = a • β
```
-/
@[simp]
theorem weylRootLinearEquiv_apply (a : P.weylGroup) (β : M) :
    weylRootLinearEquiv a β = a • β := rfl

/-- Membership in the Weyl image is tested by the inverse action. -/
theorem mem_weyl_image_iff_inv_smul_mem (a : P.weylGroup) (S : Set M) (β : M) :
    β ∈ (fun γ : M => a • γ) '' S ↔ a⁻¹ • β ∈ S := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    simpa only [inv_smul_smul] using hγ
  · intro hβ
    exact ⟨a⁻¹ • β, hβ, smul_inv_smul a β⟩

/-- The nonnegative integral span commutes with the Weyl action. -/
theorem weyl_image_addSubmonoidClosure (a : P.weylGroup) (S : Set M) :
    (fun γ : M => a • γ) '' (AddSubmonoid.closure S : Set M) =
      (AddSubmonoid.closure ((fun γ : M => a • γ) '' S) : Set M) := by
  change (weylRootLinearEquiv a).toAddEquiv '' (AddSubmonoid.closure S : Set M) =
    (AddSubmonoid.closure ((weylRootLinearEquiv a).toAddEquiv '' S) : Set M)
  simpa only [AddSubmonoid.coe_map, AddEquiv.coe_toAddMonoidHom] using
    congrArg (fun T : AddSubmonoid M => (T : Set M))
      (AddMonoidHom.map_mclosure (weylRootLinearEquiv a).toAddEquiv.toAddMonoidHom S)

/-- The equivalence is

```lean
β ∈ AddSubmonoid.closure ((fun γ : M => a • γ) '' S) ↔
      a⁻¹ • β ∈ AddSubmonoid.closure S
```
-/
theorem mem_weyl_imageClosure_iff_inv_smul_mem (a : P.weylGroup) (S : Set M) (β : M) :
    β ∈ AddSubmonoid.closure ((fun γ : M => a • γ) '' S) ↔
      a⁻¹ • β ∈ AddSubmonoid.closure S := by
  change β ∈ (AddSubmonoid.closure ((fun γ : M => a • γ) '' S) : Set M) ↔ _
  rw [← weyl_image_addSubmonoidClosure]
  exact mem_weyl_image_iff_inv_smul_mem a _ β

/-- An injective Weyl action preserves independence of a set of vectors. -/
theorem weyl_image_linearIndepOn (a : P.weylGroup) {S : Set M}
    (hS : LinearIndepOn R id S) : LinearIndepOn R id ((fun β : M => a • β) '' S) := by
  exact hS.id_imageₛ (f := (weylRootLinearEquiv a).toLinearMap)
    (weylRootLinearEquiv a).injective.injOn

variable [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]

/-- A root in the integral cone on the transported inversions is one of those
transported inversions. The inverse root is tested in the original inversion cone. -/
theorem root_mem_weyl_image_inversionClosure_iff (b : P.Base)
    (a d : P.weylGroup) (i : ι) :
    P.root i ∈ AddSubmonoid.closure ((fun β : M => a • β) '' leftRootInversions b d) ↔
      P.root i ∈ (fun β : M => a • β) '' leftRootInversions b d := by
  rw [mem_weyl_imageClosure_iff_inv_smul_mem, mem_weyl_image_iff_inv_smul_mem,
    P.weylGroup_apply_root, root_mem_inversionClosure_iff]

variable [P.IsRootSystem] [P.IsReduced]

/-- The Weyl image of inversions of a distinct-simple word is independent. -/
theorem InversionTransport.inversions_simpleWeylWord_linearIndepOn (b : P.Base)
    (a : P.weylGroup) (l : List b.support) (hl : l.Nodup) :
    LinearIndepOn R id
      ((fun β : M => a • β) '' leftRootInversions b (simpleWeylWord b l)) :=
  weyl_image_linearIndepOn a (LeftRootInversions.simpleWeylWord_linearIndepOn b l hl)

end ReductiveGroups
