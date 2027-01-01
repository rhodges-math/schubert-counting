module

public import SchubertCounting.Paper.CountingLocalPair

/-!
# Two Borel subalgebras and a conjugate (dimension count for the tangent space of the chart)

For an invertible block matrix `G`, let `W = G 𝔟⁺ G⁻¹`. The dimension of the tangent space of
`R_{a,z}` at a flag rests on `𝔟⁺ + 𝔟⁻ = 𝔤𝔩_n` (the two orbits meet transversally).
In matrix form (`finrank_upper_inf_sup`): with `U = 𝔟⁺`, `L = 𝔟⁻` (block upper and lower
matrices) and `W`,
`dim (U ∩ (L + W)) + dim (L ∩ W) + n² h² = 3 · N h²`, `N = n(n+1)/2`.
-/

@[expose] public section

namespace Counting

open Matrix Module

variable {K : Type*} [Field K] {n h : ℕ}

/-- The entries of a block matrix at the upper positions, indexed by the transposed positions. -/
def upperEntries (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    LowerIdx n → Matrix (Fin h) (Fin h) K :=
  fun p => M p.1.2 p.1.1

/-- `upperEmb` takes values in upper matrices. -/
theorem isUpper_upperEmb (f : LowerIdx n → Matrix (Fin h) (Fin h) K) :
    IsUpper (upperEmb n h K f) := fun r c hcr => by
  simp [upperEmb, not_le.mpr hcr]

/-- An upper matrix is the `upperEmb` of its upper entries. -/
theorem upperEmb_upperEntries {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)}
    (hM : IsUpper M) : upperEmb n h K (upperEntries M) = M := by
  ext r c : 1
  simp only [upperEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, upperEntries]
  split_ifs with hrc
  · rfl
  · exact (hM r c (not_le.mp hrc)).symm

/-- `upperEmb` is injective. -/
theorem upperEmb_injective : Function.Injective (upperEmb n h K) := fun f g e => funext fun p => by
  have := congrFun (congrFun e p.1.2) p.1.1
  simpa [upperEmb, p.2] using this

/-- `lowerEmb` is injective. -/
theorem lowerEmb_injective : Function.Injective (lowerEmb n h K) := fun f g e => by
  rw [← lowerRes_lowerEmb (R := K) f, ← lowerRes_lowerEmb (R := K) g, e]

/-- Membership in the range of `upperEmb`. -/
theorem mem_range_upperEmb {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} :
    M ∈ LinearMap.range (upperEmb n h K) ↔ IsUpper M :=
  ⟨fun ⟨f, e⟩ => e ▸ isUpper_upperEmb f, fun hM => ⟨_, upperEmb_upperEntries hM⟩⟩

/-- Membership in the range of `lowerEmb`. -/
theorem mem_range_lowerEmb {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} :
    M ∈ LinearMap.range (lowerEmb n h K) ↔ IsLowerTri M :=
  ⟨fun ⟨f, e⟩ => e ▸ isLowerTri_lowerEmb f, fun hM => ⟨_, lowerEmb_lowerRes hM⟩⟩

/-- `𝔟⁺ + 𝔟⁻` is everything. -/
theorem range_upperEmb_sup_lowerEmb :
    LinearMap.range (upperEmb n h K) ⊔ LinearMap.range (lowerEmb n h K) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun M => Submodule.mem_sup.2 ?_
  set U := upperEmb n h K (upperEntries M)
  refine ⟨U, ⟨_, rfl⟩, M - U, mem_range_lowerEmb.2 fun r c hrc => ?_, add_sub_cancel _ _⟩
  simp [U, upperEmb, upperEntries, hrc.le]

/-- The conjugate `G β G⁻¹` of the upper matrix with upper entries `β`. -/
def conjEmb (G Gi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) :
    (LowerIdx n → Matrix (Fin h) (Fin h) K) →ₗ[K] Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)
    where
  toFun f := G * upperEmb n h K f * Gi
  map_add' f g := by simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t f := by simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- `conjEmb` is injective. -/
theorem conjEmb_injective {G Gi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)}
    (hl : Gi * G = 1) : Function.Injective (conjEmb G Gi) := fun f g e => by
  apply upperEmb_injective (K := K)
  have e' := congrArg (fun A => Gi * A * G) e
  simp only [conjEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc] at e'
  simpa only [← Matrix.mul_assoc Gi G, hl, Matrix.one_mul, Matrix.mul_one] using e'

/-- The dimension of the space of all block matrices. -/
theorem finrank_blockMatrix :
    finrank K (Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = n * n * (h * h) := by
  change finrank K (Fin n → Fin n → Matrix (Fin h) (Fin h) K) = _
  rw [finrank_pi_fintype]
  simp only [finrank_fun_blocks, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- The dimension of the space of lower positions. -/
theorem finrank_lowerIdx :
    finrank K (LowerIdx n → Matrix (Fin h) (Fin h) K) = numLower n * (h * h) := by
  rw [finrank_fun_blocks, show Fintype.card (LowerIdx n) = numLower n from
    Fintype.card_congr (Equiv.refl _)]

/-- **Transversality of the two orbits, as a dimension count**: for `W = G 𝔟⁺ G⁻¹`,
`dim (𝔟⁺ ∩ (𝔟⁻ + W)) + dim (𝔟⁻ ∩ W) + n² h² = 3 N h²`. -/
theorem finrank_upper_inf_sup {G Gi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)}
    (hl : Gi * G = 1) :
    finrank K ↥(LinearMap.range (upperEmb n h K) ⊓
        (LinearMap.range (lowerEmb n h K) ⊔ LinearMap.range (conjEmb G Gi))) +
      finrank K ↥(LinearMap.range (lowerEmb n h K) ⊓ LinearMap.range (conjEmb G Gi)) +
      n * n * (h * h) = 3 * (numLower n * (h * h)) := by
  set U := LinearMap.range (upperEmb n h K)
  set L := LinearMap.range (lowerEmb n h K)
  set W := LinearMap.range (conjEmb G Gi)
  have hU : finrank K U = numLower n * (h * h) :=
    (LinearMap.finrank_range_of_inj upperEmb_injective).trans finrank_lowerIdx
  have hL : finrank K L = numLower n * (h * h) :=
    (LinearMap.finrank_range_of_inj lowerEmb_injective).trans finrank_lowerIdx
  have hW : finrank K W = numLower n * (h * h) :=
    (LinearMap.finrank_range_of_inj (conjEmb_injective hl)).trans finrank_lowerIdx
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq L W
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (L ⊔ W)
  have htop : U ⊔ (L ⊔ W) = ⊤ := by
    rw [← sup_assoc, range_upperEmb_sup_lowerEmb, top_sup_eq]
  rw [htop, finrank_top, finrank_blockMatrix] at h2
  omega

end Counting
