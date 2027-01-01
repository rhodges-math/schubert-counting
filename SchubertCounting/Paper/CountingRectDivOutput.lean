module

public import SchubertCounting.Paper.CountingRectDivSpaces

/-! # The output stretch in the rectangular test

In the proof of Proposition 7.16, the left row space of the block matrix
`(A₀U ⋯ A_{m-1}U)` lies in the kernel of the map (7.21) `ℛ^m → E^{1×br}`,
`(rᵢ) ↦ ∑ᵢ rᵢ Hᵢᵀ`, by (7.18): each row of `AᵢU` lies in `ℛ`, and the image of the `j`-th row
of the block matrix is the `j`-th row of `∑ᵢ AᵢUHᵢᵀ = 0`. The right column space of the block
matrix is `∑ᵢ Aᵢ𝒰`, of dimension at least `dim 𝒰` when there is no shrunk subspace, so by the
equality of left row rank and right column rank the kernel of (7.21) has dimension at least
`dim 𝒰`, and (7.21) has rank at most `(m - 1) dim 𝒰`. With the bound on the private stretches
this gives (7.22): `dim V_{𝒮_out} + ∑ᵢ dim V_{𝒮ᵢ} ≥ dim V + dim 𝒰`.
-/

@[expose] public section

namespace Counting

open Matrix Module MulOpposite Polynomial SkewFields

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {m a : ℕ} {L : RectLayout m} {γ : k}

/-- The rows of `AᵢU` lie in the row space `ℛ` of `U`. -/
theorem rectDiv_row_mem (A : Matrix (Fin a) (Fin a) E) (U : Matrix (Fin a) (Fin L.bc) E)
    (y : Fin a → E) : y ᵥ* (A * U) ∈ rectDivRowSpace U := by
  rw [← Matrix.vecMul_vecMul, rectDivRowSpace, ← range_vecMulLinear]
  exact ⟨_, rfl⟩

/-- The left row space of the block matrix `(A₀U ⋯ A_{m-1}U)`, as the image of
`y ↦ (y A₀U, …, y A_{m-1}U) ∈ ℛ^m`. -/
noncomputable def rectDivBlockRows (A : Fin m → Matrix (Fin a) (Fin a) E)
    (U : Matrix (Fin a) (Fin L.bc) E) : (Fin a → E) →ₗ[E] (Fin m → rectDivRowSpace U) :=
  LinearMap.pi fun i =>
    ((A i * U).vecMulLinear).codRestrict (rectDivRowSpace U) (rectDiv_row_mem (A i) U)

/-- The claim in the proof of Proposition 7.16: by (7.18), the row space of the block matrix
lies in the kernel of (7.21). -/
theorem rectDivBlockRows_le_ker (A : Fin m → Matrix (Fin a) (Fin a) E)
    (U : Matrix (Fin a) (Fin L.bc) E)
    (hk : ∑ i, A i * U * ((rectDivSubst L γ i).map (algebraMap k E))ᵀ = 0) :
    LinearMap.range (rectDivBlockRows A U) ≤ LinearMap.ker (rectDivRowOutput L γ U) := by
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, rectDivRowOutput_apply]
  have h : ∑ i, (y ᵥ* (A i * U)) ᵥ* ((rectDivSubst L γ i).map (algebraMap k E))ᵀ =
      y ᵥ* ∑ i, A i * U * ((rectDivSubst L γ i).map (algebraMap k E))ᵀ := by
    funext r
    simp only [Matrix.vecMul_vecMul, Finset.sum_apply, Matrix.vecMul, dotProduct,
      Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  refine h.trans ?_
  rw [hk, Matrix.vecMul_zero]

/-- The block matrix `(A₀U ⋯ A_{m-1}U)`, columns indexed through `Fin m × Fin bc ≃ Fin (m bc)`. -/
def rectDivBlock (A : Fin m → Matrix (Fin a) (Fin a) E) (U : Matrix (Fin a) (Fin L.bc) E) :
    Matrix (Fin a) (Fin (m * L.bc)) E :=
  Matrix.of fun p c => (A (finProdFinEquiv.symm c).1 * U) p (finProdFinEquiv.symm c).2

/-- The right column space of the block matrix contains `∑ᵢ Aᵢ𝒰`. -/
theorem rectDivBlock_imgSum (A : Fin m → Matrix (Fin a) (Fin a) E)
    (U : Matrix (Fin a) (Fin L.bc) E) :
    imgSum A (LinearMap.range (mulVecRight U)) ≤
      LinearMap.range (mulVecRight (rectDivBlock A U)) := by
  classical
  refine iSup_le fun i => ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine ⟨fun c => if (finProdFinEquiv.symm c).1 = i then w (finProdFinEquiv.symm c).2 else 0,
    funext fun p => ?_⟩
  simp only [mulVecRight_apply, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, rectDivBlock, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

/-- **Rank of (7.21).** Without shrunk subspaces, (7.18) bounds the rank of (7.21) by
`(m - 1) dim 𝒰`. -/
theorem rectDivRowOutput_rank_le (A : Fin m → Matrix (Fin a) (Fin a) E)
    (U : Matrix (Fin a) (Fin L.bc) E)
    (hU : ∀ W : Submodule Eᵐᵒᵖ (Fin a → E), finrank Eᵐᵒᵖ W ≤ finrank Eᵐᵒᵖ (imgSum A W))
    (hk : ∑ i, A i * U * ((rectDivSubst L γ i).map (algebraMap k E))ᵀ = 0) :
    finrank E (LinearMap.range (rectDivRowOutput L γ U)) ≤ m * rightRank U - rightRank U := by
  -- the row space of the block matrix has dimension at least `dim 𝒰`
  let κ : (Fin m → rectDivRowSpace U) →ₗ[E] (Fin (m * L.bc) → E) :=
    LinearMap.pi fun c => (LinearMap.proj (finProdFinEquiv.symm c).2) ∘ₗ
      (rectDivRowSpace U).subtype ∘ₗ LinearMap.proj (finProdFinEquiv.symm c).1
  have hκ : Function.Injective κ := by
    intro z z' h
    funext i
    apply Subtype.ext
    funext j
    have h' := congrFun h (finProdFinEquiv (i, j))
    change ((z (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 : Fin L.bc → E)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) =
      ((z' (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 : Fin L.bc → E)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) at h'
    rwa [Equiv.symm_apply_apply] at h'
  have hκΨ : κ ∘ₗ rectDivBlockRows A U = (rectDivBlock A U).vecMulLinear := by
    refine LinearMap.ext fun y => funext fun c => ?_
    rfl
  have hrows : rightRank U ≤ finrank E (LinearMap.range (rectDivBlockRows A U)) := by
    calc rightRank U ≤ finrank Eᵐᵒᵖ (imgSum A (LinearMap.range (mulVecRight U))) := hU _
      _ ≤ rightRank (rectDivBlock A U) := Submodule.finrank_mono (rectDivBlock_imgSum A U)
      _ = finrank E (LinearMap.range (rectDivBlock A U).vecMulLinear) := by
          rw [coeffRightRank_eq_rowSpan, range_vecMulLinear]
      _ = finrank E (LinearMap.range (rectDivBlockRows A U)) := by
          rw [← hκΨ, LinearMap.range_comp]
          exact (Submodule.equivMapOfInjective _ hκ _).finrank_eq.symm
  have hker : rightRank U ≤ finrank E (LinearMap.ker (rectDivRowOutput L γ U)) :=
    hrows.trans (Submodule.finrank_mono (rectDivBlockRows_le_ker A U hk))
  have hrn := LinearMap.finrank_range_add_finrank_ker (rectDivRowOutput L γ U)
  have hdom : finrank E (Fin m → rectDivRowSpace U) = m * rightRank U := by
    rw [Module.finrank_pi_fintype, ← rectDivRowSpace_finrank]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **(7.22).** `dim V_{𝒮_out} + ∑ᵢ dim V_{𝒮ᵢ} ≥ dim V + dim 𝒰`. -/
theorem rectDiv_long_stretches (hm : 0 < m) (hL : L.Distinct γ)
    (A : Fin m → Matrix (Fin a) (Fin a) E) (U : Matrix (Fin a) (Fin L.bc) E)
    (hU : ∀ W : Submodule Eᵐᵒᵖ (Fin a → E), finrank Eᵐᵒᵖ W ≤ finrank Eᵐᵒᵖ (imgSum A W))
    (hk : ∑ i, A i * U * ((rectDivSubst L γ i).map (algebraMap k E))ᵀ = 0) :
    finrank E (rectDivSpace L γ U) + rightRank U ≤
      finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivOut L γ)) +
        ∑ i, finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivPriv L γ i)) := by
  have hout := rectDivVanish_add (rectDivSpace L γ U) (rectDivOut L γ)
  rw [rectDivSpace_map_output] at hout
  have hrank := rectDivRowOutput_rank_le A U hU hk
  have hpriv : m * rightRank U ≤
      ∑ i, finrank E (rectPolyVanish (rectDivSpace L γ U) (rectDivPriv L γ i)) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ =>
      rectDiv_private_ge hL U i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hmu : rightRank U ≤ m * rightRank U := Nat.le_mul_of_pos_left _ hm
  omega

end Counting
