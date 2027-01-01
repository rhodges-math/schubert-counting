module

public import SchubertCounting.Paper.CountingRankIncreaseLaur
public import SchubertCounting.Paper.CountingRankSecondBound

/-!
# Increase of the rank

Suppose an improving product exists, with the chain `x_0, …, x_{l-1}` and the closing direction
`C_i ⊗ E_{ab}`. Replace each `Y_j` by `Y_j ⊗ I_l` and add `z E_{ab} ⊗ E_{p+1,p}` along the
cycle. Hence the rank over `𝔻_K(z)` is greater than `thl`. Specializing `z` at one of more
than `thl + 1` values in `K` keeps the rank greater than `thl`.

* `submatrix_mulVec_eq`: a combination of selected columns is the image of a vector;
* `exists_cycle_affZ`: an improving chain of length `l` gives, along a cycle, a pencil
  `M(Y ⊗ I_l) + z M(edges)` of rank greater than `l · rank M(Y)` over `E((z))`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

/-- `A_{·J} w = A (∑_k w_k e_{J k})`. -/
theorem submatrix_mulVec_eq {R : Type*} [Ring R] {m N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix m N R) {s : ℕ} (J : Fin s → N) (w : Fin s → R) :
    A.submatrix id J *ᵥ w = A *ᵥ fun j => ∑ k, if J k = j then w k else 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Increase over the series.** An improving chain of length `l` (the chain
`x_0, …, x_{l-1}` of `js` followed by the direction `d`, with `(C_i ⊗ E_{ab}) x_{l-1} ∉ im M(Y)`)
gives directions `ds` along a cycle of length `l` for which `M(Y ⊗ I_l) + z M(edges)` has rank
greater than `l · rank M(Y)` over `E((z))`. -/
theorem exists_cycle_affZ (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    {js : List (F × ι × ι)} {x : Fin n × ι → E} (hc : WongChain (tensMat C Y) (dirMat C) js x)
    (d : F × ι × ι) (hd : dirMat C d *ᵥ x ∉ LinearMap.range (mulVecRight (tensMat C Y))) :
    ∃ ds : Fin (js.length + 1) → F × ι × ι,
      rightRank (tensMat C Y) * (js.length + 1) + 1 ≤
        rightRank (affZ (tensMat C (cycBase (l := js.length + 1) Y))
          (tensMat C (cycEdges (K := K) ds))) := by
  classical
  set M := tensMat C Y
  set len := js.length
  set R := rightRank M
  obtain ⟨xs, ds0, h0, hs, hl⟩ := exists_chainSeq hc
  let ds : Fin (len + 1) → F × ι × ι := Fin.snoc (α := fun _ => F × ι × ι) ds0 d
  have hds : ∀ p : Fin len, ds p.castSucc = ds0 p := fun p => by simp [ds]
  have hdl : ds (Fin.last len) = d := by simp [ds]
  obtain ⟨J, -, hJ⟩ := exists_cols M (le_refl R)
  let P₀ := tensMat C (cycBase (l := len + 1) Y)
  let P₁ := tensMat C (cycEdges (K := K) ds)
  have hP₀ : ∀ v p, P₀ *ᵥ cycLift v p = cycLift (M *ᵥ v) p := fun v p =>
    tensMat_cycBase_mulVec C Y v p
  let X : Matrix (Fin n × (ι × Fin (len + 1))) (Option (Fin R × Fin (len + 1))) (Laur E) :=
    fun s j => match j with
      | none => cycVec xs s
      | some kp => laurVec (cycLift (Pi.single (J kp.1) (1 : E)) kp.2) s
  set W := affZ P₀ P₁ * X
  have hcyc := affZ_cycVec C Y xs ds h0 (fun p => by rw [hds]; exact hs p)
  have hlift : ∀ kp : Fin R × Fin (len + 1), ∀ s,
      W s (some kp) = MNSeries.C ((P₀ *ᵥ cycLift (Pi.single (J kp.1) 1) kp.2) s) +
        piPow 1 * MNSeries.C ((P₁ *ᵥ cycLift (Pi.single (J kp.1) 1) kp.2) s) := fun kp s =>
    congrFun (affZ_mulVec_laurVec P₀ P₁ (cycLift (Pi.single (J kp.1) 1) kp.2)) s
  have hnone : ∀ s, W s none = if s.2.2 = 0 then MNSeries.C ((-1) ^ len *
      (dirMat C (ds (Fin.last len)) *ᵥ xs (Fin.last len)) (s.1, s.2.1)) else 0 :=
    fun s => hcyc s
  have hW : ∀ s j, ∀ e < 0, coeffL (W s j) e = 0 := by
    intro s j e he
    cases j with
    | none =>
      rw [hnone]
      split_ifs
      · rw [coeffL_C, ite_eq_right he.ne]
      · rfl
    | some kp =>
      rw [hlift, coeffL_add, coeffL_piPow_mul, coeffL_C, coeffL_C, ite_eq_right he.ne,
        ite_eq_right (by omega), add_zero]
  have hcoef : ∀ kp : Fin R × Fin (len + 1), ∀ s, coeffL (W s (some kp)) 0 =
      if s.2.2 = kp.2 then M (s.1, s.2.1) (J kp.1) else 0 := fun kp s => by
    rw [hlift, coeffL_add, coeffL_piPow_mul, coeffL_C, coeffL_C, hP₀]
    simp [cycLift]
  have hcoefn : ∀ s, coeffL (W s none) 0 = if s.2.2 = 0 then
      (-1) ^ len * (dirMat C d *ᵥ x) (s.1, s.2.1) else 0 := fun s => by
    rw [hnone, hdl, hl]
    split_ifs
    · rw [coeffL_C, ite_eq_left rfl]
    · rfl
  have hW0 : ∀ v, W.map (fun w => coeffL w 0) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have heq : ∀ a b p, (M.submatrix id J *ᵥ fun k => v (some (k, p))) (a, b) +
        (if p = 0 then (dirMat C d *ᵥ x) (a, b) * ((-1) ^ len * v none) else 0) = 0 := by
      intro a b p
      have := congrFun hv (a, b, p)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_option,
        Pi.zero_apply] at this
      simp only [hcoef, hcoefn, Fintype.sum_prod_type] at this
      refine Eq.trans ?_ this
      rw [add_comm]
      congr 1
      · split_ifs with hp
        · rw [← mul_assoc]
          congr 1
          exact ((Commute.neg_one_left _).pow_left len).eq.symm
        · rw [zero_mul]
      · simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hc0 : (-1) ^ len * v none = 0 := by
      by_contra hne
      apply hd
      refine ⟨fun j => (∑ k, if J k = j then v (some (k, 0)) else 0) *
        -((-1) ^ len * v none)⁻¹, ?_⟩
      funext ⟨a, b⟩
      rw [mulVecRight_apply, mulVec_rmul, ← submatrix_mulVec_eq]
      dsimp only
      have h1 := heq a b 0
      rw [ite_eq_left rfl, add_eq_zero_iff_eq_neg] at h1
      rw [h1, neg_mul_neg, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hv0 : v none = 0 := by
      rcases mul_eq_zero.mp hc0 with h | h
      · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      · exact h
    have hvp : ∀ p, (fun k => v (some (k, p))) = 0 := fun p => hJ _ (by
      funext t
      have := heq t.1 t.2 p
      rw [hv0, mul_zero, mul_zero, ite_self, add_zero] at this
      exact this)
    funext j
    cases j with
    | none => exact hv0
    | some kp => exact congrFun (hvp kp.2) kp.1
  have hker := ker_of_constTerm W hW hW0
  have h1 := card_le_rightRank_of_ker W hker
  have h2 : rightRank W ≤ rightRank (affZ P₀ P₁) := rightRank_mul_le _ _
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at h1
  exact ⟨ds, h1.trans h2⟩

end Counting
