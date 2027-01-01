module

public import SchubertCounting.Paper.CountingCyclicKernelEval
public import SchubertCounting.Paper.CountingSquareTestSemilinear

/-! # The cyclic kernel lemma (Lemma 7.27)

Let `k = m + 1` (the text's `b_r`), let `σ` generate a cyclic group of order dividing `k` acting on
`L/K` with `α, σ α, …, σ^{k-1} α` distinct, and let `Q_i(z)` be the cyclic deformations (7.26) of
the padded matrices `(H_i 0)`. Let `τ` be a ring endomorphism of the central field `M ⊆ E` extending
`σ`, `ρ` an endomorphism of `E` extending `τ` with `ρ^{kt} = id` that fixes the coefficients `A_i`,
and `β ∈ M` with `β, τ β, …, τ^{ak} β` distinct.

If `A_rect(H)` is injective over `E₀`, `a ≤ s` and `s(k - b_c) < k`, then
`A_sq(β) = ∑_i A_i ⊗ Q_i(β)` is invertible (`cyclic_kernel`).

The proof: if `A_sq(β)` were singular, then by (7.29) so is every `A_sq(τ^i β)`; the evaluation
map (7.30) gives `0 < dim ker A_sq(z)` over `E(z)`, and (7.28), (7.31), (7.32) give
`dim ker A_sq(z) < k`. The semilinear operator `φ(p) = J(z) ψ(p)` (`ψ` applying `ρ` to
coefficients) preserves `ker A_sq(z)`; on a right basis its coordinate matrix `C` satisfies
(7.33) and (7.34) with `h = kt` and `z' = z^t`. Taking `ord_z` of determinants (Lemma 7.25)
gives `kt · orddet C = t · dim ker A_sq(z)`, so `k` divides `dim ker A_sq(z)`, a contradiction.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

section Order

variable {E : Type*} [DivisionRing E]

private theorem cycOrd_product (ψ : Frac E Unit →+* Frac E Unit)
    (hψ : ∀ x, cycOrdZ E (ψ x) = cycOrdZ E x) {r : ℕ} (C : Matrix (Fin r) (Fin r) (Frac E Unit))
    (j : ℕ) : divisionRingDetOrder (cycOrdZ E) (sqSemilinearProduct ψ C j) =
      j • divisionRingDetOrder (cycOrdZ E) C := by
  induction j with
  | zero =>
    change divisionRingDetOrder (cycOrdZ E) 1 = _
    rw [← diagonal_one, detOrder_scalar _ one_ne_zero, zero_smul]
    simp [val0]
  | succ j ih =>
    change divisionRingDetOrder (cycOrdZ E) (C * (sqSemilinearProduct ψ C j).map ψ) = _
    rw [(det_order _ _ _).1, detOrder_map_eq _ ψ hψ, ih, succ_nsmul, add_comm]

private theorem cycVal_pow (t : ℕ) : val0 (cycOrdZ E) ((sqVar : Frac E Unit) ^ t) = t := by
  apply WithTop.coe_injective
  rw [coe_val0 _ (pow_ne_zero t sqVar_ne_zero), AddValuation.map_pow, cycOrdZ_var]
  simp

/-- **(7.33), (7.34).** Let `B` be a square matrix over `E(z)` and `J = Id_a ⊗ J_z` with
`B J = J ψ(B)`, where `ψ` applies `ρ` to coefficients and `ρ^{kt} = id`. On a right basis `X` of
`ker B` the operator `φ(p) = J ψ(p)` has a coordinate matrix `C` with `J ψ(X) = X C`; its
`kt`-th power is `z^t` (7.33), and `C ψ(C) ⋯ ψ^{kt-1}(C) = z^t Id` (7.34). -/
theorem cycKernel_coordinates {a m t : ℕ} (ρ : E →+* E) (hρ : ρ^[(m + 1) * t] = id)
    (B : Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) (Frac E Unit))
    (hB : B * foldedRepeatHom (foldedShift sqVar) =
      foldedRepeatHom (foldedShift sqVar) * B.map (mapCoeffs ρ)) :
    (∀ v : Fin a × Fin (m + 1) → Frac E Unit,
      (sqPhi (mapCoeffs ρ) (foldedRepeatHom (foldedShift sqVar)))^[(m + 1) * t] v =
        fun p => (sqVar : Frac E Unit) ^ t * v p) ∧
      ∃ (X : Matrix (Fin a × Fin (m + 1)) (Fin (rightNullity B)) (Frac E Unit))
        (C : Matrix (Fin (rightNullity B)) (Fin (rightNullity B)) (Frac E Unit)),
        Function.Injective (mulVecRight X) ∧ LinearMap.range (mulVecRight X) = rightKer B ∧
        foldedRepeatHom (foldedShift sqVar) * X.map (mapCoeffs ρ) = X * C ∧
        sqSemilinearProduct (mapCoeffs ρ) C ((m + 1) * t) =
          diagonal fun _ => (sqVar : Frac E Unit) ^ t := by
  have hJ : (foldedRepeatHom (a := a) (foldedShift (m := m) (sqVar : Frac E Unit))).map
      (mapCoeffs ρ) = foldedRepeatHom (foldedShift sqVar) := by
    rw [foldedRepeat_map, foldedShift_map, mapCoeffs_sqVar]
  have hJh : (foldedRepeatHom (a := a) (foldedShift (m := m) (sqVar : Frac E Unit))) ^
      ((m + 1) * t) = diagonal fun _ => (sqVar : Frac E Unit) ^ t := by
    rw [pow_mul, ← map_pow, foldedShift_pow_cycle]
    have h1 : foldedRepeatHom (a := a)
        (diagonal fun _ : Fin (m + 1) => (sqVar : Frac E Unit)) = diagonal fun _ => sqVar :=
      foldedRepeat_scalar _
    rw [h1, diagonal_pow]
    rfl
  have hψ := mapCoeffs_iterate ρ _ hρ
  have hz : ∀ x, Commute ((sqVar : Frac E Unit) ^ t) x := fun x => (sqVar_commute x).pow_left t
  exact ⟨sqPhi_iterate _ _ _ _ hψ hJ hJh,
    sqKernel_coordinates _ B _ _ _ hz hψ hJ hJh hB⟩

/-- The kernel dimension is a multiple of `k`: from (7.34), `ord_z` of determinants (Lemma 7.25)
gives `kt · orddet C = t · dim ker B`. -/
theorem cycNullity_dvd {a m t : ℕ} (ht : 0 < t) (ρ : E →+* E) (hρ : ρ^[(m + 1) * t] = id)
    (B : Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) (Frac E Unit))
    (hB : B * foldedRepeatHom (foldedShift sqVar) =
      foldedRepeatHom (foldedShift sqVar) * B.map (mapCoeffs ρ)) :
    ((m + 1 : ℕ) : ℤ) ∣ (rightNullity B : ℤ) := by
  obtain ⟨-, X, C, -, -, -, hprod⟩ := cycKernel_coordinates ρ hρ B hB
  have hd := cycOrd_product (mapCoeffs ρ) (cycOrdZ_mapCoeffs ρ) C ((m + 1) * t)
  rw [hprod, detOrder_scalar _ (pow_ne_zero t sqVar_ne_zero), cycVal_pow] at hd
  obtain ⟨k, hk⟩ : ∃ k, (m + 1) * t = k + 1 := ⟨(m + 1) * t - 1, by
    have : 0 < (m + 1) * t := Nat.mul_pos (Nat.succ_pos m) ht
    omega⟩
  cases hC : divisionRingDetOrder (cycOrdZ E) C with
  | top =>
    rw [hC, hk, succ_nsmul, WithTop.add_top] at hd
    exact absurd hd WithTop.coe_ne_top
  | coe c =>
    rw [hC, ← WithTop.coe_nsmul, WithTop.coe_eq_coe] at hd
    refine ⟨c, ?_⟩
    have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
    apply mul_right_cancel₀ ht'
    simp only [nsmul_eq_mul, Nat.cast_mul] at hd
    push_cast at hd ⊢
    linarith

end Order

/-- **Lemma 7.27.** If `A_rect(H)` is injective over `E₀`, `a ≤ s`, `b_c ≤ k` and
`s(k - b_c) < k` (`k = m + 1`), then `A_sq(β) = ∑_i A_i ⊗ Q_i(β)` is invertible, where `Q_i(z)` is
the cyclic deformation (7.26) of `(H_i 0)`, provided `β, τ β, …, τ^{ak} β` are distinct for a
ring endomorphism `τ` of the central field `M` extending `σ`, which in turn extends to an
endomorphism `ρ` of `E` with `ρ^{kt} = id` fixing the coefficients of every `A_i`. -/
theorem cyclic_kernel {K L M E₀ E : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [DivisionRing E₀] [Algebra K E₀] [DivisionRing E]
    [Algebra K E] [Algebra L E] [Algebra M E] [IsScalarTower K L E] [IsScalarTower L M E]
    {m l a b s t : ℕ}
    (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1) (α : L)
    (hα : Function.Injective fun p : Fin (m + 1) => (σ ^ p.val) α)
    (τ : M →+* M) (hτ : ∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x))
    (β : M) (hβ : Function.Injective fun j : Fin (a * (m + 1) + 1) => τ^[j] β)
    (ρ : E →+* E) (hρM : ∀ x : M, ρ (algebraMap M E x) = algebraMap M E (τ x))
    (ht : 0 < t) (hρ : ρ^[(m + 1) * t] = id)
    (g : E₀ →+* E) (hg : ∀ x : K, g (algebraMap K E₀ x) = algebraMap K E x)
    (A : Fin l → Matrix (Fin a) (Fin a) E₀) (hA : ∀ i p q, ρ (g (A i p q)) = g (A i p q))
    (ha : a ≤ s) (hb : b ≤ m + 1) (hgap : s * (m + 1 - b) < m + 1)
    (H : Fin l → Matrix (Fin (m + 1)) (Fin b) K)
    (hH : Function.Injective (mulVecRight (foldedTensor A H))) :
    IsUnit (tensMat (fun i => (A i).map g) fun i =>
      (cycDeform σ α (foldedPadded (H i))).map (Polynomial.eval₂RingHom (algebraMap L M) β)) := by
  classical
  let Y := fun i => foldedPadded (H i)
  let B := cycSquare σ α Y g A
  rw [← cycSquare_at]
  have hcard : Fintype.card (Fin a × Fin (m + 1)) = a * (m + 1) := by simp
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    exact isUnit_of_subsingleton _
  by_contra hsing
  have hρL : ∀ x : L, ρ (algebraMap L E x) = algebraMap L E (σ x) := fun x => by
    rw [IsScalarTower.algebraMap_apply L M E, hρM, hτ, ← IsScalarTower.algebraMap_apply]
  have hpos : 0 < a * (m + 1) := Nat.mul_pos ha0 (Nat.succ_pos m)
  have hβ0 : β ≠ 0 := by
    intro h0
    have h01 := @hβ ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [h0, iterate_map_zero])
    exact absurd (congrArg Fin.val h01) (by simp)
  have hξ : Function.Injective
      fun i : Fin (Fintype.card (Fin a × Fin (m + 1)) + 1) => τ^[i] β := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h := @hβ ⟨i, by omega⟩ ⟨j, by omega⟩ hij
    exact Fin.ext (Fin.mk.inj_iff.mp h)
  have hsing' : ∀ i : Fin (Fintype.card (Fin a × Fin (m + 1)) + 1),
      ¬ IsUnit (B.map (cycAt E (τ^[i] β))) := fun i =>
    cycSingular_iterate σ hσ α hα Y g A ρ hρL hA τ hρM β hβ0 hsing i
  have hdeg := cycSquare_natDegree σ α Y g A
  have hlow := cycFrac_nullity_pos B hdeg _ hξ hsing' (by omega)
  obtain ⟨-, hnull1, hlt⟩ := cycKernel_bound (M := M) σ α hα g hg A ha hb hgap H hH
  have hcmp := cycRank_comparison B hdeg
  have hOne : (B.map fun f => f.eval 1) = B.map (cycAt E (1 : M)) := by
    congr 1
    funext f
    exact (cycAt_one f).symm
  rw [hOne] at hcmp
  have hs1 := rightRank_add_rightNullity (B.map (cycAt E (1 : M)))
  have hsz := rightRank_add_rightNullity (B.map (cycFrac E))
  change rightNullity (B.map (cycAt E (1 : M))) = _ at hnull1
  have hup : rightNullity (B.map (cycFrac E)) < m + 1 := by omega
  obtain ⟨c, hc⟩ := cycNullity_dvd ht ρ hρ (B.map (cycFrac E))
    (cycSquare_frobenius_frac σ hσ α hα Y g A ρ hρL hA)
  have h1 : (0 : ℤ) < rightNullity (B.map (cycFrac E)) := by exact_mod_cast hlow
  have h2 : (rightNullity (B.map (cycFrac E)) : ℤ) < m + 1 := by exact_mod_cast hup
  rw [hc] at h1 h2
  push_cast at h1 h2
  have hc0 : 0 < c := by nlinarith
  nlinarith

end

end Counting
