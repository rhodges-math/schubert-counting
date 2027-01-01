module

public import SchubertCounting.Paper.CountingRankSecondCentral

/-!
# The smallest maximizing source

Let `W` be the smallest subspace of the first `th` coordinates containing the columns of all
`P_j` and invariant under all `B_j`. Thus in the transformed coordinates the source
`W ⊕ 𝔻_K^{(r-t)h}` maps into `W ⊕ 0` under all the directions. For any subspace of the source
the difference between its dimension and that of the sum of its images is at most
`dim ker M(Y)`, since the current matrix is a linear combination of the directions. Equality
forces the subspace to contain the kernel and its image under the current matrix to be the
entire sum of the images.

Coordinate-free form. For a matrix `M` and directions `Δ_j` over a division
ring with `M S ⊆ ∑_j Δ_j S` for every subspace `S`:

* a *chain* (`WongChain M Δ js x`) is a sequence `x_0 ∈ ker M`, `M x_k = Δ_{j_k} x_{k-1}`; its
  points span `chainSpan M Δ` (in the transformed coordinates of the increase this is
  `W ⊕ 𝔻^{(r-t)h}`: the kernel together with the successive images of the columns of the `P_j`
  under the `B_j`); an *improving product* is a chain with `Δ_j x ∉ im M`;
* `dDef_le`: `dim S - dim ∑_j Δ_j S ≤ dim ker M`; `dDef_eq_imp`: equality forces
  `ker M ⊆ S` and `M S = ∑_j Δ_j S`;
* `chainSpan_le`: every source attaining the bound contains `chainSpan M Δ`;
* `dDef_chainSpan`: without an improving product, `chainSpan M Δ` attains the bound.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {R : Type*} [DivisionRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] {J : Type*}

/-- The sum of the images `∑_j Δ_j S`. -/
noncomputable def dirSum (Δ : J → Matrix τ σ R) (S : Submodule Rᵐᵒᵖ (σ → R)) :
    Submodule Rᵐᵒᵖ (τ → R) :=
  ⨆ j, S.map (mulVecRight (Δ j))

/-- `dim S - dim ∑_j Δ_j S`. -/
noncomputable def dDef (Δ : J → Matrix τ σ R) (S : Submodule Rᵐᵒᵖ (σ → R)) : ℤ :=
  (finrank Rᵐᵒᵖ S : ℤ) - finrank Rᵐᵒᵖ (dirSum Δ S)

/-- Chains `x_0 ∈ ker M`, `M x_k = Δ_{j_k} x_{k-1}` (the list of directions is reversed). -/
inductive WongChain (M : Matrix τ σ R) (Δ : J → Matrix τ σ R) : List J → (σ → R) → Prop
  | base {x : σ → R} : M *ᵥ x = 0 → WongChain M Δ [] x
  | step {js : List J} {x x' : σ → R} (j : J) :
      WongChain M Δ js x → M *ᵥ x' = Δ j *ᵥ x → WongChain M Δ (j :: js) x'

/-- The span of the points of all chains. -/
noncomputable def chainSpan (M : Matrix τ σ R) (Δ : J → Matrix τ σ R) :
    Submodule Rᵐᵒᵖ (σ → R) :=
  Submodule.span Rᵐᵒᵖ {x | ∃ js, WongChain M Δ js x}

omit [Fintype τ] in
/-- `Δ_j S ⊆ ∑_j Δ_j S`. -/
theorem mulVec_mem_dirSum (Δ : J → Matrix τ σ R) {S : Submodule Rᵐᵒᵖ (σ → R)} (j : J)
    {x : σ → R} (hx : x ∈ S) : Δ j *ᵥ x ∈ dirSum Δ S :=
  (le_iSup (fun j => S.map (mulVecRight (Δ j))) j) ⟨x, hx, rfl⟩

omit [Fintype τ] in
/-- Rank–nullity on a subspace: `dim S = dim M S + dim (S ∩ ker M)`. -/
theorem finrank_eq_map_add (M : Matrix τ σ R) (S : Submodule Rᵐᵒᵖ (σ → R)) :
    finrank Rᵐᵒᵖ S = finrank Rᵐᵒᵖ (S.map (mulVecRight M)) +
      finrank Rᵐᵒᵖ (S ⊓ rightKer M : Submodule Rᵐᵒᵖ (σ → R)) := by
  let g := (mulVecRight M).domRestrict S
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e := (Submodule.equivMapOfInjective S.subtype S.injective_subtype
    ((LinearMap.ker (mulVecRight M)).comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rw [← h, e]
  rfl

variable {M : Matrix τ σ R} {Δ : J → Matrix τ σ R}

/-- **`dim S - dim ∑_j Δ_j S ≤ dim ker M`** when `M S ⊆ ∑_j Δ_j S`. -/
theorem dDef_le (hM : ∀ S, S.map (mulVecRight M) ≤ dirSum Δ S) (S : Submodule Rᵐᵒᵖ (σ → R)) :
    dDef Δ S ≤ rightNullity M := by
  have h1 := finrank_eq_map_add M S
  have h2 := Submodule.finrank_mono (hM S)
  have h3 : finrank Rᵐᵒᵖ (S ⊓ rightKer M : Submodule Rᵐᵒᵖ (σ → R)) ≤ rightNullity M :=
    Submodule.finrank_mono inf_le_right
  unfold dDef
  omega

/-- **Equality forces `ker M ⊆ S` and `M S = ∑_j Δ_j S`.** -/
theorem dDef_eq_imp (hM : ∀ S, S.map (mulVecRight M) ≤ dirSum Δ S)
    {S : Submodule Rᵐᵒᵖ (σ → R)} (h : dDef Δ S = rightNullity M) :
    rightKer M ≤ S ∧ dirSum Δ S = S.map (mulVecRight M) := by
  have h1 := finrank_eq_map_add M S
  have h2 := Submodule.finrank_mono (hM S)
  have h3 : finrank Rᵐᵒᵖ (S ⊓ rightKer M : Submodule Rᵐᵒᵖ (σ → R)) ≤ rightNullity M :=
    Submodule.finrank_mono inf_le_right
  unfold dDef at h
  refine ⟨?_, ?_⟩
  · have : (S ⊓ rightKer M : Submodule Rᵐᵒᵖ (σ → R)) = rightKer M :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by unfold rightNullity at h h3; omega)
    rw [← this]
    exact inf_le_left
  · exact (Submodule.eq_of_le_of_finrank_eq (hM S) (by omega)).symm

/-- **Every source attaining the bound contains all chains.** -/
theorem chainSpan_le (hM : ∀ S, S.map (mulVecRight M) ≤ dirSum Δ S)
    {S : Submodule Rᵐᵒᵖ (σ → R)} (h : dDef Δ S = rightNullity M) : chainSpan M Δ ≤ S := by
  obtain ⟨hker, heq⟩ := dDef_eq_imp hM h
  refine Submodule.span_le.mpr ?_
  rintro x ⟨js, hc⟩
  induction hc with
  | base hx => exact hker (mem_rightKer.mpr hx)
  | @step js x x' j _ hx' ih =>
    have : Δ j *ᵥ x ∈ S.map (mulVecRight M) := by
      rw [← heq]
      exact mulVec_mem_dirSum Δ j ih
    obtain ⟨s, hs, hs'⟩ := this
    have hk : x' - s ∈ rightKer M := by
      rw [mem_rightKer, Matrix.mulVec_sub, hx', ← hs', mulVecRight_apply, sub_self]
    have := S.add_mem hs (hker hk)
    rwa [add_sub_cancel] at this

omit [Fintype τ] in
/-- The kernel consists of chain points. -/
theorem rightKer_le_chainSpan : rightKer M ≤ chainSpan M Δ := fun _ hx =>
  Submodule.subset_span ⟨[], WongChain.base (mem_rightKer.mp hx)⟩

omit [Fintype τ] in
/-- **Without an improving product, the chains attain the bound.** -/
theorem dDef_chainSpan (hM : ∀ S, S.map (mulVecRight M) ≤ dirSum Δ S)
    (hno : ∀ js x j, WongChain M Δ js x → Δ j *ᵥ x ∈ LinearMap.range (mulVecRight M)) :
    dDef Δ (chainSpan M Δ) = rightNullity M := by
  have hle : dirSum Δ (chainSpan M Δ) ≤ (chainSpan M Δ).map (mulVecRight M) := by
    refine iSup_le fun j => ?_
    rw [chainSpan, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, ⟨js, hc⟩, rfl⟩
    obtain ⟨x', hx'⟩ := hno js x j hc
    exact ⟨x', Submodule.subset_span ⟨j :: js, WongChain.step j hc hx'⟩, hx'⟩
  have heq := le_antisymm hle (hM _)
  have h1 := finrank_eq_map_add M (chainSpan M Δ)
  have hk : (chainSpan M Δ ⊓ rightKer M : Submodule Rᵐᵒᵖ (σ → R)) = rightKer M :=
    inf_eq_right.mpr rightKer_le_chainSpan
  rw [hk] at h1
  unfold dDef rightNullity
  rw [heq]
  omega

end Counting
