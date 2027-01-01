module

public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootParameters
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupPinnedRoots
public import SchubertCounting.ReductiveGroups.Groups.Reductive.GroupRootQuotient
public import SchubertCounting.ReductiveGroups.Groups.Additive.GaClosedImmersion

/-! # Root parameters from a pinned Chevalley system

Integration of root vectors and compatibility with the fixed rank-one maps
use the original root spaces, independently of Bruhat multiplication.
-/

@[expose] public section

noncomputable section
namespace ReductiveGroups.ReductiveGroupData

open LieAlgebra LieModule TauCeti

universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (G : ReductiveGroupData K)

/-- The tangent center quotient is injective on each nonzero root-character space. -/
theorem root_quotient_injective (r : G.rootIndex) {a b : G.tangent}
    (ha : a ∈ G.rootWeightSpace r) (hb : b ∈ G.rootWeightSpace r)
    (h : centerQuotientLieHom (K := K) a = centerQuotientLieHom (K := K) b) : a = b := by
  have he : G.rootWeightQuotientEquiv r ⟨a, ha⟩ =
      G.rootWeightQuotientEquiv r ⟨b, hb⟩ := by
    apply Subtype.ext
    simpa only [rootWeightQuotientEquiv_apply] using h
  exact congrArg Subtype.val ((G.rootWeightQuotientEquiv r).injective he)

/-- Chevalley-normalized root parameters matching both fixed simple-root maps.
Signed representative transport requires a further proof for these same maps. -/
def IsPinnedRootParameters (ω : G.centerQuotient ≃ₗ⁅K⁆ G.centerQuotient)
    (x : Weight K G.cartan G.centerQuotient → G.centerQuotient)
    (φ : G.rootIndex → G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K) : Prop :=
  IsChevalleySystem ω x ∧
    (∀ r, gaAffineGroupTangent (φ r) ∈ G.rootWeightSpace r ∧
      centerQuotientLieHom (K := K) (gaAffineGroupTangent (φ r)) = x r.val ∧
      Function.Surjective (φ r)) ∧
    (∀ i : G.rootBase.support,
      φ i.val = G.simpleRootMap i ∧ φ (-i.val) = G.negativeSimpleRootMap i)

/-- Every normalized parameter tangent is nonzero. -/
theorem IsPinnedRootParameters.tangent_ne_zero
    {ω : G.centerQuotient ≃ₗ⁅K⁆ G.centerQuotient}
    {x : Weight K G.cartan G.centerQuotient → G.centerQuotient}
    {φ : G.rootIndex → G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K}
    (h : G.IsPinnedRootParameters ω x φ) (r : G.rootIndex) :
    gaAffineGroupTangent (φ r) ≠ 0 := by
  intro hz
  have he := (h.2.1 r).2.1
  rw [hz, map_zero] at he
  exact h.1.toIsSl2System.ne_zero r.val (LieSubalgebra.isNonZero_coe_root r) he.symm

/-- A Chevalley system pinned by the fixed simple tangents integrates to compatible root maps. -/
theorem exists_rootParameters_of_pinning
    (ω : G.centerQuotient ≃ₗ⁅K⁆ G.centerQuotient)
    (x : Weight K G.cartan G.centerQuotient → G.centerQuotient)
    (hx : IsChevalleySystem ω x)
    (hi : ∀ i : G.rootBase.support,
      x i.val.val = centerQuotientLieHom (K := K)
        (gaAffineGroupTangent (G.simpleRootMap i)) ∧
      x (-i.val.val) = centerQuotientLieHom (K := K)
        (gaAffineGroupTangent (G.negativeSimpleRootMap i))) :
    ∃ φ : G.rootIndex → G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K,
      G.IsPinnedRootParameters ω x φ := by
  let d (r : G.rootIndex) : G.rootWeightSpace r :=
    (G.rootWeightQuotientEquiv r).symm ⟨x r.val, hx.toIsSl2System.mem_rootSpace r.val⟩
  let φ (r : G.rootIndex) : G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K :=
    (G.existsUnique_rootParameter r (d r) (d r).property).choose
  have hφ (r : G.rootIndex) : gaAffineGroupTangent (φ r) = (d r : G.tangent) :=
    (G.existsUnique_rootParameter r (d r) (d r).property).choose_spec.1
  have hm (r : G.rootIndex) : gaAffineGroupTangent (φ r) ∈ G.rootWeightSpace r := by
    rw [hφ]
    exact (d r).property
  have hq (r : G.rootIndex) :
      centerQuotientLieHom (K := K) (gaAffineGroupTangent (φ r)) = x r.val := by
    rw [hφ]
    exact (G.rootWeightQuotientEquiv_apply r (d r)).symm.trans
      (congrArg Subtype.val ((G.rootWeightQuotientEquiv r).apply_symm_apply
        ⟨x r.val, hx.toIsSl2System.mem_rootSpace r.val⟩))
  have hn (r : G.rootIndex) : gaAffineGroupTangent (φ r) ≠ 0 := by
    intro hz
    have he := hq r
    rw [hz, map_zero] at he
    exact hx.toIsSl2System.ne_zero r.val (LieSubalgebra.isNonZero_coe_root r) he.symm
  refine ⟨φ, hx, ?_, ?_⟩
  · intro r
    exact ⟨hm r, hq r, gaMorphism_surjective_of_tangent_ne_zero (φ r) (hn r)⟩
  · intro i
    constructor
    · apply gaMorphism_ext_of_tangent_eq
      exact root_quotient_injective G i.val (hm i.val) (G.simpleRootMap_tangent_mem i)
        ((hq i.val).trans (hi i).1)
    · apply gaMorphism_ext_of_tangent_eq
      exact root_quotient_injective G (-i.val) (hm (-i.val))
        (G.negativeRootMap_tangent_mem i) ((hq (-i.val)).trans (hi i).2)

/-- Compatible normalized root parameters exist without a Bruhat-system hypothesis. -/
theorem exists_pinnedRootParameters :
    ∃ (ω : G.centerQuotient ≃ₗ⁅K⁆ G.centerQuotient)
      (x : Weight K G.cartan G.centerQuotient → G.centerQuotient)
      (φ : G.rootIndex → G.coordinateAlgebra →ₐc[K] SymmetricAlgebra K K),
      G.IsPinnedRootParameters ω x φ := by
  obtain ⟨ω, x, hx, hi⟩ := G.exists_pinnedChevalleySystem
  exact ⟨ω, x, G.exists_rootParameters_of_pinning ω x hx hi⟩

end ReductiveGroups.ReductiveGroupData
