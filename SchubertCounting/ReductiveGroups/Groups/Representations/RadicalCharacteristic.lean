module

public import SchubertCounting.ReductiveGroups.Lie.Roots.RadicalCharacteristic
public import SchubertCounting.ReductiveGroups.Groups.Representations.AdjointRepresentation
public import SchubertCounting.ReductiveGroups.Groups.Tangents.FiniteTypeAffineGroupDiff
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation

/-!
# Adjoint Radical Characteristic

The original affine group's point adjoint action preserves the solvable
radical and its bracket with the tangent Lie algebra. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K B : Type*} [Field K] [CommRing B] [HopfAlgebra K B]

/-- The tangent Lie algebra at the identity of the affine group with coordinate Hopf algebra
`B`: the `K`-derivations of `B` into `K` along the counit. -/
abbrev affineTangent :=
  Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)

/-- An ordinary group point acts by a Lie automorphism on the
original group's tangent derivations. -/
def affineGroupAdjointLieEquiv (g : WithConv (B →ₐ[K] K)) :
    affineTangent (K := K) (B := B) ≃ₗ⁅K⁆ affineTangent (K := K) (B := B) where
  toFun := affineGroupAdjointRepresentation g
  invFun := affineGroupAdjointRepresentation g⁻¹
  map_add' := (affineGroupAdjointRepresentation g).map_add
  map_smul' := (affineGroupAdjointRepresentation g).map_smul
  map_lie' := by
    intro d₁ d₂
    simpa only [affineGroupAdjointRepresentation_apply] using
      (Derivation.adDerivation_lie K
        ((TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K B K).symm g) d₁ d₂)
  left_inv := by
    intro d
    change affineGroupAdjointRepresentation g⁻¹
      (affineGroupAdjointRepresentation g d) = d
    rw [← mul_apply_eq_comp, ← map_mul]
    simp
  right_inv := by
    intro d
    change affineGroupAdjointRepresentation g
      (affineGroupAdjointRepresentation g⁻¹ d) = d
    rw [← mul_apply_eq_comp, ← map_mul]
    simp

/-- The equality is

```lean
affineGroupAdjointLieEquiv g d = affineGroupAdjointRepresentation g d
```
-/
@[simp] theorem affineGroupAdjointLieEquiv_apply
    (g : WithConv (B →ₐ[K] K)) (d : affineTangent (K := K) (B := B)) :
    affineGroupAdjointLieEquiv g d = affineGroupAdjointRepresentation g d := rfl

variable [Algebra.FiniteType K B]

/-- Point adjoints preserve `[𝔤, radical 𝔤]` inside the original
tangent Lie algebra. -/
theorem affineGroupAdjoint_bracket_radical (g : WithConv (B →ₐ[K] K))
    (d : affineTangent (K := K) (B := B))
    (hd : d ∈ ⁅(⊤ : LieIdeal K (affineTangent (K := K) (B := B))),
      LieAlgebra.radical K (affineTangent (K := K) (B := B))⁆) :
    affineGroupAdjointRepresentation g d ∈
      ⁅(⊤ : LieIdeal K (affineTangent (K := K) (B := B))),
        LieAlgebra.radical K (affineTangent (K := K) (B := B))⁆ := by
  have := finiteTypeAffineGroup_tangent_finite (K := K) (B := B)
  rw [← bracket_radical_map_lieEquiv (affineGroupAdjointLieEquiv g)]
  exact LieIdeal.mem_map (f := (affineGroupAdjointLieEquiv g).toLieHom) hd

end ReductiveGroups
