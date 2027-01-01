module

public import SchubertCounting.Paper.CountingPreserveSetup
public import SchubertCounting.Paper.CountingDigitsInvariance
public import SchubertCounting.Paper.CountingRankSecondSub
public import SchubertCounting.Paper.CountingRankRoundBlocks

/-! # Descent of shrunk subspaces (Lemma 7.43)

For coefficient matrices `A_i` over `𝔅` and the extension `e₀ : 𝔅 → 𝔅_F`, the dimension loss
`δ(W) = dim W - dim ∑_i A_i W` of right subspaces `W ⊆ 𝔅_F^a` is `defect`.

* `δ` is supermodular, `δ(W₁ ∩ W₂) + δ(W₁ + W₂) ≥ δ(W₁) + δ(W₂)`; hence it has a
  unique smallest maximizer `U₀` (`exists_isSmallestMax`, `IsSmallestMax.unique`).
* `smallestMax_invariant`: every ring endomorphism `σ` of `𝔅_F` fixing `𝔅` satisfies
  `σ_*(U₀) = U₀`.
* **Lemma 7.43** `descent_shrunk`: a shrunk subspace over `𝔅_F` gives one over `𝔅`. The basis of
  `U₀` normalized to the identity on a set of pivot rows is fixed by every such `σ`, because the
  normalized basis of a subspace is unique; its entries lie in the fixed ring `𝔅`.
-/

@[expose] public section

namespace Counting.Preserve

open Matrix Module SkewFields

variable {R R₀ : Type*} [DivisionRing R] [DivisionRing R₀] {a : ℕ} {ι : Type*}

/-- **Invariance of the smallest maximizer.** The smallest maximizer `U₀` of the dimension loss of
coefficients from `𝔅` is invariant under every ring endomorphism `σ` of `𝔅_F` fixing `𝔅`:
`σ_*(U₀) = U₀`. -/
theorem smallestMax_invariant (e₀ : R →+* R₀) (A : ι → Matrix (Fin a) (Fin a) R)
    {U₀ : Submodule R₀ᵐᵒᵖ (Fin a → R₀)}
    (hU : IsSmallestMax (fun i => mulVecRight ((A i).map e₀)) U₀) (σ : R₀ →+* R₀)
    (hσ : ∀ x, σ (e₀ x) = e₀ x) : extSub σ U₀ = U₀ := by
  have hA : (fun i => ((A i).map e₀).map σ) = fun i => (A i).map e₀ := by
    funext i
    rw [Matrix.map_map]
    exact congrArg (A i).map (funext hσ)
  have hδ : defectL (fun i => mulVecRight ((A i).map e₀)) (extSub σ U₀) =
      defectL (fun i => mulVecRight ((A i).map e₀)) U₀ := by
    have h := defect_extSub σ (fun i => (A i).map e₀) U₀
    rw [hA] at h
    exact h
  have hle := hU.2 _ hδ
  exact (Submodule.eq_of_le_of_finrank_eq hle (finrank_extSub σ U₀).symm).symm

private theorem fixed_basis (e₀ : R →+* R₀) {r : ℕ} (N : Matrix (Fin a) (Fin r) R₀)
    (J : Fin r → Fin a) (hJ : N.submatrix J id = 1) (U₀ : Submodule R₀ᵐᵒᵖ (Fin a → R₀))
    (hN : LinearMap.range (mulVecRight N) = U₀)
    (hinv : ∀ σ : R₀ →+* R₀, (∀ x, σ (e₀ x) = e₀ x) → extSub σ U₀ = U₀)
    (σ : R₀ →+* R₀) (hσ : ∀ x, σ (e₀ x) = e₀ x) (i : Fin a) (j : Fin r) :
    σ (N i j) = N i j := by
  classical
  let c : Fin a → R₀ := fun k => N k j
  have hc : c ∈ U₀ := by
    rw [← hN]
    refine ⟨Pi.single j 1, ?_⟩
    funext k
    simp [c, mulVecRight_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hσc : (fun k => σ (c k)) ∈ U₀ := by
    rw [← hinv σ hσ]
    exact Submodule.subset_span ⟨c, hc, rfl⟩
  rw [← hN] at hσc
  obtain ⟨x, hx⟩ := hσc
  have hxJ : x = Pi.single j 1 := by
    funext t
    have h := congrFun hx (J t)
    have hr : (N *ᵥ x) (J t) = x t := by
      have := congrFun (congrFun hJ t)
      simp only [Matrix.submatrix_apply, id] at this
      simp only [Matrix.mulVec, dotProduct, this, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mulVecRight_apply, hr] at h
    rw [h]
    have hJt := congrFun (congrFun hJ t) j
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply] at hJt
    simp only [c, hJt, Pi.single_apply]
    by_cases htj : t = j
    · simp [htj]
    · simp [htj, map_zero]
  have h := congrFun hx i
  rw [hxJ, mulVecRight_apply] at h
  simpa [c, Matrix.mulVec, dotProduct, Pi.single_apply] using h.symm

/-- **Lemma 7.43.** Let `A_i` be matrices over `𝔅` and let `𝔅_F` have fixed ring `𝔅`. If some
right subspace `V ⊆ 𝔅_F^a` satisfies `dim V > dim ∑_i A_i V`, then some right subspace
`U ⊆ 𝔅^a` satisfies `dim U > dim ∑_i A_i U`. -/
theorem descent_shrunk (e₀ : R →+* R₀) (he : FixedDescends e₀)
    (A : ι → Matrix (Fin a) (Fin a) R) (V : Submodule R₀ᵐᵒᵖ (Fin a → R₀))
    (hV : finrank R₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) V) < finrank R₀ᵐᵒᵖ V) :
    ∃ U : Submodule Rᵐᵒᵖ (Fin a → R), finrank Rᵐᵒᵖ (imgSum A U) < finrank Rᵐᵒᵖ U := by
  classical
  let C₀ := fun i => mulVecRight ((A i).map e₀)
  obtain ⟨U₀, hU₀⟩ := exists_isSmallestMax C₀
  have hd : 0 < defectL C₀ U₀ := by
    have h := hU₀.1 V
    have hV' : 0 < defectL C₀ V := by
      change 0 < (finrank R₀ᵐᵒᵖ V : ℤ) - finrank R₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) V)
      omega
    omega
  have hinv := fun σ hσ => smallestMax_invariant e₀ A hU₀ σ hσ
  obtain ⟨M, hM, hn⟩ := exists_basisMat U₀
  have hker : ∀ v, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hb : rightKer M = ⊥ := Submodule.finrank_eq_zero.mp hn
    have hmem : v ∈ rightKer M := mem_rightKer.mpr hv
    rw [hb] at hmem
    exact (Submodule.mem_bot _).mp hmem
  obtain ⟨G, hG⟩ := exists_leftInv M hker
  obtain ⟨J, ⟨u, hu⟩⟩ := exists_rows_isUnit M G hG
  let N := M * (u⁻¹).val
  have hNM : N * u.val = M := by
    simp only [N, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hJ : N.submatrix J id = 1 := by
    have h : N.submatrix J id = M.submatrix J id * (u⁻¹).val := by
      ext i k
      simp [N, Matrix.mul_apply]
    rw [h, ← hu, Units.mul_inv]
  have hN' : LinearMap.range (mulVecRight N) = LinearMap.range (mulVecRight M) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨(u⁻¹).val *ᵥ x, by simp [N, mulVecRight_apply, Matrix.mulVec_mulVec]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨u.val *ᵥ x, by
        simp only [mulVecRight_apply, Matrix.mulVec_mulVec, hNM]⟩
  have hN : LinearMap.range (mulVecRight N) = U₀ := hN'.trans hM
  have hfix := fixed_basis e₀ N J hJ U₀ hN hinv
  have hdesc : ∀ i j, ∃ x, e₀ x = N i j := fun i j => he _ fun σ hσ => hfix σ hσ i j
  choose B₀ hB using hdesc
  let B : Matrix (Fin a) _ R := Matrix.of B₀
  have hBN : B.map e₀ = N := Matrix.ext fun i j => hB i j
  let U := LinearMap.range (mulVecRight B)
  have hU : extSub e₀ U = U₀ := by
    rw [extSub_range, hBN, hN]
  refine ⟨U, ?_⟩
  have h := defect_extSub e₀ A U
  rw [hU] at h
  change defectL C₀ U₀ = (finrank Rᵐᵒᵖ U : ℤ) - finrank Rᵐᵒᵖ (imgSum A U) at h
  omega

end Counting.Preserve
