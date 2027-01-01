module

public import SchubertCounting.Paper.CountingRectDivSubst
public import SchubertCounting.Paper.CountingRectDivObstruction
public import SchubertCounting.Paper.CountingRectVanishingPoly
public import SchubertCounting.Paper.CountingRectObstruction
public import SchubertCounting.Paper.CountingCoeffPathBasisRank

/-! # The row space of a kernel matrix and its interpolants

In the proof of Proposition 7.16, a nonzero kernel tuple of `A_rect(H)` is a nonzero matrix
`U ∈ Mat_{a×bc}(E)` with (7.18) `∑ᵢ Aᵢ U Hᵢᵀ = 0`. Let `𝒰` be its right column space and `ℛ`
its left row space (`rectDivRowSpace`), so `dim ℛ = dim 𝒰`. As `z` ranges over `ℛ`, the
interpolant `fᵢ = ∑ⱼ zⱼ L_{i,j}` ranges over `Vᵢ` (`rectDivSpaceAt`); put
`V = V₀ + ⋯ + V_{m-1}` (`rectDivSpace`, the image of `ℛ^m` under `(zᵢ) ↦ ∑ᵢ fᵢ`). Then:

* evaluation on `𝒮_in` is an isomorphism `Vᵢ ≅ ℛ`, so `dim Vᵢ = dim 𝒰`, and (7.19)
  `dim 𝒰 ≤ dim V ≤ m dim 𝒰`;
* evaluation on `𝒮_in` maps `V` onto `ℛ`, so (7.20) `dim V_{𝒮_in} = dim V - dim 𝒰`;
* `Vᵢ ⊆ V_{𝒮ᵢ}`, so `dim V_{𝒮ᵢ} ≥ dim 𝒰`;
* by (7.7), evaluation on `𝒮_out` maps `V` onto the image of the map (7.21)
  `ℛ^m → E^{1×br}`, `(rᵢ) ↦ ∑ᵢ rᵢ Hᵢᵀ` (`rectDivRowOutput`).
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite Polynomial SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {m a : ℕ} (L : RectLayout m) (γ : k)

/-- **(7.18).** A kernel tuple `(u₁, …, u_{bc})` of `A_rect(H)`, as the matrix `U` with columns
`u_r`, satisfies `∑ᵢ Aᵢ U Hᵢᵀ = 0`. -/
theorem rectDiv_kernel_eq {bc br : ℕ} (A : Fin m → Matrix (Fin a) (Fin a) E)
    (Y : Fin m → Matrix (Fin br) (Fin bc) k) (u : Fin bc → Fin a → E)
    (hu : foldedTensor A Y *ᵥ rectGroup a bc u = 0) :
    ∑ i, A i * Matrix.of (fun q r => u r q) * ((Y i).map (algebraMap k E))ᵀ = 0 :=
  (rectKernel_iff A Y (Matrix.of fun q r => u r q)).mp hu

/-- The left row space `ℛ ⊆ E^{1×bc}` of a matrix `U`. -/
def rectDivRowSpace {n : ℕ} (U : Matrix (Fin a) (Fin n) E) : Submodule E (Fin n → E) :=
  Submodule.span E (Set.range U.row)

/-- Left row rank equals right column rank: `dim ℛ = dim 𝒰`. -/
theorem rectDivRowSpace_finrank {n : ℕ} (U : Matrix (Fin a) (Fin n) E) :
    finrank E (rectDivRowSpace U) = rightRank U :=
  (coeffRightRank_eq_rowSpan U).symm

/-- The space `Vᵢ = {∑ⱼ zⱼ L_{i,j} | z ∈ ℛ}`. -/
noncomputable def rectDivSpaceAt (U : Matrix (Fin a) (Fin L.bc) E) (i : Fin m) :
    Submodule E E[X] :=
  (rectDivRowSpace U).map (rectDivInterp L γ i)

/-- The map `ℛ^m → E[x]`, `(zᵢ) ↦ ∑ᵢ ∑ⱼ (zᵢ)ⱼ L_{i,j}`. -/
noncomputable def rectDivSpaceMap (U : Matrix (Fin a) (Fin L.bc) E) :
    (Fin m → rectDivRowSpace U) →ₗ[E] E[X] :=
  ∑ i, (rectDivInterp L γ i) ∘ₗ (rectDivRowSpace U).subtype ∘ₗ LinearMap.proj i

/-- The space `V = V₀ + ⋯ + V_{m-1}`, as the image of `ℛ^m`. -/
noncomputable def rectDivSpace (U : Matrix (Fin a) (Fin L.bc) E) : Submodule E E[X] :=
  LinearMap.range (rectDivSpaceMap L γ U)

/-- **(7.21).** The map `ℛ^m → E^{1×br}`, `(r₀, …, r_{m-1}) ↦ ∑ᵢ rᵢ Hᵢᵀ`. -/
noncomputable def rectDivRowOutput (U : Matrix (Fin a) (Fin L.bc) E) :
    (Fin m → rectDivRowSpace U) →ₗ[E] (Fin L.br → E) :=
  ∑ i, ((rectDivSubst L γ i).map (algebraMap k E))ᵀ.vecMulLinear ∘ₗ
    (rectDivRowSpace U).subtype ∘ₗ LinearMap.proj i

variable {L γ}

/-- The map `ℛ^m → E[x]` sends `(zᵢ)` to `∑ᵢ fᵢ`. -/
theorem rectDivSpaceMap_apply (U : Matrix (Fin a) (Fin L.bc) E)
    (z : Fin m → rectDivRowSpace U) :
    rectDivSpaceMap L γ U z = ∑ i, rectDivInterp L γ i (z i) := by
  simp [rectDivSpaceMap]

/-- The map (7.21) sends `(rᵢ)` to `∑ᵢ rᵢ Hᵢᵀ`. -/
theorem rectDivRowOutput_apply (U : Matrix (Fin a) (Fin L.bc) E)
    (z : Fin m → rectDivRowSpace U) :
    rectDivRowOutput L γ U z =
      ∑ i, (z i : Fin L.bc → E) ᵥ* ((rectDivSubst L γ i).map (algebraMap k E))ᵀ := by
  simp [rectDivRowOutput]

/-- `V` is finite-dimensional. -/
instance (U : Matrix (Fin a) (Fin L.bc) E) : FiniteDimensional E (rectDivSpace L γ U) := by
  unfold rectDivSpace
  infer_instance

/-- `V` is the sum `V₀ + ⋯ + V_{m-1}`. -/
theorem rectDivSpace_eq_iSup (U : Matrix (Fin a) (Fin L.bc) E) :
    rectDivSpace L γ U = ⨆ i, rectDivSpaceAt L γ U i := by
  classical
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · rintro _ ⟨z, rfl⟩
    rw [rectDivSpaceMap_apply]
    exact Submodule.sum_mem _ fun i _ => le_iSup (fun i => rectDivSpaceAt L γ U i) i
      ⟨z i, (z i).2, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨Pi.single i ⟨r, hr⟩, ?_⟩
    rw [rectDivSpaceMap_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [hj]

/-- Evaluation on the input stretch is a left inverse of `z ↦ fᵢ`. -/
theorem rectDivInterp_injective (hL : L.Distinct γ) (i : Fin m) :
    Function.Injective (rectDivInterp (E := E) L γ i) := by
  intro z z' h
  funext r
  rw [← rectDivInterp_input hL i z r, ← rectDivInterp_input hL i z' r, h]

/-- `dim Vᵢ = dim ℛ`. -/
theorem rectDivSpaceAt_finrank (hL : L.Distinct γ) (U : Matrix (Fin a) (Fin L.bc) E)
    (i : Fin m) : finrank E (rectDivSpaceAt L γ U i) = rightRank U := by
  rw [← rectDivRowSpace_finrank, rectDivSpaceAt]
  exact (Submodule.equivMapOfInjective _ (rectDivInterp_injective hL i) _).finrank_eq.symm

/-- **(7.19).** `dim 𝒰 ≤ dim V ≤ m dim 𝒰`. -/
theorem rectDiv_interpolant_dims (hm : 0 < m) (hL : L.Distinct γ)
    (U : Matrix (Fin a) (Fin L.bc) E) :
    rightRank U ≤ finrank E (rectDivSpace L γ U) ∧
      finrank E (rectDivSpace L γ U) ≤ m * rightRank U := by
  refine ⟨?_, ?_⟩
  · rw [← rectDivSpaceAt_finrank hL U ⟨0, hm⟩]
    refine Submodule.finrank_mono ?_
    rw [rectDivSpace_eq_iSup]
    exact le_iSup (fun i => rectDivSpaceAt L γ U i) _
  · calc finrank E (rectDivSpace L γ U) ≤ finrank E (Fin m → rectDivRowSpace U) :=
          LinearMap.finrank_range_le _
      _ = m * rightRank U := by
          rw [Module.finrank_pi_fintype, ← rectDivRowSpace_finrank]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Every polynomial in `V` has degree below `bc + n` when every private stretch has length at
most `n`. -/
theorem rectDivSpace_degree (hL : L.Distinct γ) (U : Matrix (Fin a) (Fin L.bc) E) {n : ℕ}
    (hn : ∀ i, L.privLen i ≤ n) : rectDivSpace L γ U ≤ degreeLT E (L.bc + n) := by
  rintro _ ⟨z, rfl⟩
  rw [rectDivSpaceMap_apply]
  exact Submodule.sum_mem _ fun i _ =>
    degreeLT_mono (Nat.add_le_add_left (hn i) _) (rectDivInterp_mem hL i _)

/-- Rank–nullity for the evaluation of a finite-dimensional `V ⊆ E[x]` at central points. -/
theorem rectDivVanish_add {n : ℕ} (V : Submodule E E[X]) [FiniteDimensional E V]
    (x : Fin n → k) :
    finrank E (rectPolyVanish V x) + finrank E (V.map (rectPolyEval x)) = finrank E V := by
  let f := (rectPolyEval (E := E) x).domRestrict V
  have hf := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hf
  have hk : finrank E ((LinearMap.ker (rectPolyEval (E := E) x)).comap V.subtype) =
      finrank E (rectPolyVanish V x) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    rfl
  omega

/-- Evaluation on the input stretch maps `V` onto `ℛ`. -/
theorem rectDivSpace_map_input (hm : 0 < m) (hL : L.Distinct γ)
    (U : Matrix (Fin a) (Fin L.bc) E) :
    (rectDivSpace L γ U).map (rectPolyEval (rectDivIn L γ)) = rectDivRowSpace U := by
  classical
  have hcomp (z : Fin m → rectDivRowSpace U) :
      rectPolyEval (rectDivIn L γ) (rectDivSpaceMap L γ U z) = ∑ i, (z i : Fin L.bc → E) := by
    funext r
    rw [rectDivSpaceMap_apply, map_sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => rectDivInterp_input hL i _ r
  rw [rectDivSpace, ← LinearMap.range_comp]
  refine le_antisymm ?_ fun r hr => ?_
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.comp_apply, hcomp]
    exact Submodule.sum_mem _ fun i _ => (z i).2
  · refine ⟨Pi.single ⟨0, hm⟩ ⟨r, hr⟩, ?_⟩
    rw [LinearMap.comp_apply, hcomp, Finset.sum_eq_single ⟨0, hm⟩ (fun j _ hj => ?_)
      (by simp)]
    · simp
    · simp [hj]

/-- **(7.20).** `dim V_{𝒮_in} = dim V - dim ℛ = dim V - dim 𝒰`. -/
theorem rectDiv_input_stretch (hm : 0 < m) (hL : L.Distinct γ)
    (U : Matrix (Fin a) (Fin L.bc) E) :
    finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivIn L γ)) =
      finrank E (rectDivSpace L γ U) - rightRank U := by
  have h := rectDivVanish_add (rectDivSpace L γ U) (rectDivIn L γ)
  rw [rectDivSpace_map_input hm hL, rectDivRowSpace_finrank] at h
  omega

/-- On a private stretch, `Vᵢ ⊆ V_{𝒮ᵢ}`, so `dim V_{𝒮ᵢ} ≥ dim 𝒰`. -/
theorem rectDiv_private_ge (hL : L.Distinct γ) (U : Matrix (Fin a) (Fin L.bc) E) (i : Fin m) :
    rightRank U ≤ finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivPriv L γ i)) := by
  have hfin : FiniteDimensional E (rectPolyVanish (rectDivSpace L γ U) (rectDivPriv L γ i)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  rw [← rectDivSpaceAt_finrank hL U i]
  refine Submodule.finrank_mono (le_inf ?_ ?_)
  · rw [rectDivSpace_eq_iSup]
    exact le_iSup (fun i => rectDivSpaceAt L γ U i) i
  · rintro _ ⟨z, -, rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun r => rectDivInterp_private i z r)

/-- By (7.7), evaluation on the output stretch maps `V` onto the image of (7.21). -/
theorem rectDivSpace_map_output (U : Matrix (Fin a) (Fin L.bc) E) :
    (rectDivSpace L γ U).map (rectPolyEval (rectDivOut L γ)) =
      LinearMap.range (rectDivRowOutput L γ U) := by
  rw [rectDivSpace, ← LinearMap.range_comp]
  congr 1
  refine LinearMap.ext fun z => funext fun r => ?_
  rw [LinearMap.comp_apply, rectDivSpaceMap_apply, map_sum, rectDivRowOutput_apply,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rectDivSubst_eval]
  rfl

end Counting
