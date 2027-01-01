module

public import SchubertCounting.Paper.CountingRankRoundSpan
public import SchubertCounting.Paper.CountingRankRoundBlocks
public import SchubertCounting.Paper.CountingRankIncreaseLaur

/-!
# Rounding the rank

Suppose a substitution of size `h` gives rank greater than `(t-1)h`, where `1 ≤ t ≤ r`. We show
how to obtain a substitution of the same size for which a square on `t` whole block rows and `t`
whole block columns is invertible.

* `rightRank_submatrix_le`: deleting rows and columns does not increase the rank;
* `HasBlocks M t`: an invertible square of `M` on `ρ ≥ t` whole block rows and block columns;
* `exists_round`: **rounding** over a finite field `K` with `|K| > nh` and a cyclic extension `L/K`
  of degree `h`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Sub

variable {R : Type*} [DivisionRing R] {m n a b : Type*} [Fintype n] [Fintype b]

/-- **Deleting rows and columns does not increase the rank.** -/
theorem rightRank_submatrix_le (A : Matrix m n R) (rs : a → m) (cs : b → n) :
    rightRank (A.submatrix rs cs) ≤ rightRank A := by
  classical
  have h : LinearMap.range (mulVecRight (A.submatrix rs cs)) ≤
      (LinearMap.range (mulVecRight A)).map (LinearMap.funLeft Rᵐᵒᵖ R rs) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨A *ᵥ fun j => ∑ k ∈ Finset.univ.filter (fun k => cs k = j), x k,
      ⟨_, rfl⟩, ?_⟩
    funext i
    simp only [LinearMap.funLeft_apply, mulVecRight_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ cs (fun k => A (rs i) (cs k) * x k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

omit [Fintype b] in
/-- A matrix of rank equal to its number of columns has trivial kernel. -/
theorem ker_of_card_le_rightRank (A : Matrix m n R) (h : Fintype.card n ≤ rightRank A) :
    ∀ v, A *ᵥ v = 0 → v = 0 := by
  have := rightRank_add_rightNullity A
  unfold rightNullity at this
  have h0 : rightKer A = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro v hv
  have : v ∈ rightKer A := mem_rightKer.mpr hv
  rwa [h0, Submodule.mem_bot] at this

end Sub

/-- **An invertible square on `ρ ≥ t` whole block rows and block columns.** -/
def HasBlocks {E : Type*} [DivisionRing E] {n : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin n × ι) (Fin n × ι) E) (t : ℕ) : Prop :=
  ∃ (ρ : ℕ) (R S : Fin ρ → Fin n), t ≤ ρ ∧
    ∀ v, M.submatrix (Prod.map R id) (Prod.map S id) *ᵥ v = 0 → v = 0

section Blocks

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] {m r : ℕ} (σ : L ≃ₐ[K] L)

variable {F : Type*} [Fintype F] {n : ℕ}

/-- **The matrix of blocks `∑_i C_i ⊗ V(c_i)`** over the cyclic algebra. -/
noncomputable def cycBlocks (hσ : σ ^ (m + 1) = 1) (C : F → Matrix (Fin n) (Fin n) (SkewD K r))
    (c : F → Fin (m + 1) → L) : Matrix (Fin n) (Fin n) (cycS (cycRho r σ) (m := m)) :=
  fun p q => ⟨∑ i, scalD (C i p q) * cycVz r σ (c i), Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (scalD_mem σ _) (cycVz_mem σ hσ (c i))⟩

/-- **The flattened blocks are the affine matrix `M(V_low) + z M(V_up)`.** -/
theorem flatMat_cycBlocks (hσ : σ ^ (m + 1) = 1) (C : F → Matrix (Fin n) (Fin n) (SkewD K r))
    (c : F → Fin (m + 1) → L) :
    flatMat ((cycBlocks σ hσ C c).map (cycS (cycRho r σ)).subtype) =
      affZ (tensMat (extC L C) fun i => cycVlow σ (c i))
        (tensMat (extC L C) fun i => cycVup σ (c i)) := by
  refine Matrix.ext fun pa qb => ?_
  obtain ⟨p, a⟩ := pa
  obtain ⟨q, b⟩ := qb
  change (∑ i, scalD (C i p q) * cycVz r σ (c i) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur (SkewD L r))) a b = _
  simp only [Matrix.sum_apply, scalD, Matrix.diagonal_mul, cycVz, affZ,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tensMat, extC, algebraMap_skewD, cycVlow,
    cycVup, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hab : a < b <;> simp [hab, piPow_comm, mul_assoc]


end Blocks

end Counting
