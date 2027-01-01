module

public import SchubertCounting.Paper.CountingRankRoundMain

/-!
# Size reduction

If `h > t + 1`, delete the last row and column of each `Y_i`. The invertible square on `ρ ≥ t`
whole blocks loses `ρ` rows and `ρ` columns, so the rank of the smaller substitution is at least
`ρ(h-2) > (t-1)(h-1)`, and rounding applies again at size `h - 1`.

* `ker_submatrix_cols`: deleting columns of a matrix with trivial kernel keeps it trivial;
* `le_rank_dropLast`: deleting the last row of each block lowers the rank by at most `ρ`;
* `tensMat_dropLast`: deleting the last row and column of each `Y_i`;
* `rank_reduce`: **size reduction**.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Del

variable {R : Type*} [DivisionRing R]

/-- **Deleting columns** of a matrix with trivial kernel keeps the kernel trivial. -/
theorem ker_submatrix_cols {m n γ : Type*} [Fintype n] [Fintype γ] (A : Matrix m n R)
    (hA : ∀ v, A *ᵥ v = 0 → v = 0) {g : γ → n} (hg : Function.Injective g) :
    ∀ w, A.submatrix id g *ᵥ w = 0 → w = 0 := by
  classical
  intro w hw
  have h1 : A.submatrix id g *ᵥ w = A *ᵥ fun j => ∑ c, if g c = j then w c else 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have h2 := congrFun (hA _ (h1 ▸ hw))
  funext c
  have := h2 (g c)
  simp only [hg.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at this
  exact this

/-- **Deleting the last row of each of `ρ` blocks** of a matrix with trivial kernel leaves rank
at least the number of columns minus `ρ`. -/
theorem le_rank_dropLast {ρ h : ℕ} {γ : Type*} [Fintype γ]
    (A : Matrix (Fin ρ × Fin (h + 1)) γ R) (hA : ∀ v, A *ᵥ v = 0 → v = 0) :
    Fintype.card γ ≤ rightRank (A.submatrix (Prod.map id Fin.castSucc) id) + ρ := by
  set B := A.submatrix (Prod.map id Fin.castSucc) id
  let φ : rightKer B →ₗ[Rᵐᵒᵖ] (Fin ρ → R) :=
    (LinearMap.funLeft Rᵐᵒᵖ R (fun a : Fin ρ => (a, Fin.last h))).comp
      ((mulVecRight A).comp (rightKer B).subtype)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hv⟩ h0
    rw [LinearMap.mem_ker] at h0
    rw [Submodule.mem_bot, Submodule.mk_eq_zero]
    refine hA v (funext fun ac => ?_)
    obtain ⟨a, c⟩ := ac
    induction c using Fin.lastCases with
    | last => exact congrFun h0 a
    | cast c => exact congrFun (mem_rightKer.mp hv) (a, c)
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [finrank_columns, Fintype.card_fin] at h1
  have h2 := rightRank_add_rightNullity B
  unfold rightNullity at h2
  omega

end Del

/-- **Deleting the last row and column of each `Y_i`.** -/
theorem tensMat_dropLast {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
    {F : Type*} [Fintype F] {n h : ℕ} (C : F → Matrix (Fin n) (Fin n) E)
    (Y : F → Matrix (Fin (h + 1)) (Fin (h + 1)) K) :
    tensMat C (fun i => (Y i).submatrix Fin.castSucc Fin.castSucc) =
      (tensMat C Y).submatrix (Prod.map id Fin.castSucc) (Prod.map id Fin.castSucc) := rfl

/-- **Size reduction.** An invertible square on `ρ ≥ t` whole blocks of size
`h + 1 > t + 1` gives rank greater than `(t - 1) h` after deleting the last row and column of every
block. -/
theorem rank_reduce {E : Type*} [DivisionRing E] {n h t : ℕ}
    (M : Matrix (Fin n × Fin (h + 1)) (Fin n × Fin (h + 1)) E) (hb : HasBlocks M t)
    (ht1 : 1 ≤ t) (ht : t < h) :
    (t - 1) * h <
      rightRank (M.submatrix (Prod.map id Fin.castSucc) (Prod.map id Fin.castSucc)) := by
  obtain ⟨ρ, Rr, S, hρ, hQ⟩ := hb
  have hA := ker_submatrix_cols _ hQ (g := Prod.map id Fin.castSucc)
    (fun x y hxy => by
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      exact Prod.ext h1 (Fin.castSucc_injective _ h2))
  have h1 := le_rank_dropLast _ hA
  have h2 := rightRank_submatrix_le
    (M.submatrix (Prod.map id Fin.castSucc) (Prod.map id Fin.castSucc))
    (Prod.map Rr id) (Prod.map S id)
  have e : (M.submatrix (Prod.map id Fin.castSucc) (Prod.map id Fin.castSucc)).submatrix
      (Prod.map Rr id) (Prod.map S id) =
      ((M.submatrix (Prod.map Rr id) (Prod.map S id)).submatrix id
        (Prod.map id Fin.castSucc)).submatrix (Prod.map id Fin.castSucc) id := rfl
  rw [e] at h2
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le hρ
  have k1 : (t + e') * h = t * h + e' * h := add_mul _ _ _
  have k2 : e' ≤ e' * h := Nat.le_mul_of_pos_right _ (by omega)
  have k3 : (t - 1) * h + h = t * h := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
  omega

end Counting
