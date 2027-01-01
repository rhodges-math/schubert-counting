module

public import SchubertCounting.Paper.CountingRankSecondSub

/-!
# Changing one scalar at a time

In particular, when changing one scalar in an affine matrix, we can preserve a given invertible
square of order `l` by testing any `l + 1` distinct central scalars. Change the scalar
coefficients one at a time from `L` to `K` while preserving rank greater than `(t-1)h`.

For a division ring `E` with a central field `L`:

* `exists_cols`: a matrix of rank `≥ s` has `s` columns with trivial kernel;
  `le_rightRank_of_cols`: conversely;
* `le_rank_affZ`: rank at one central scalar `≤` rank of `P₀ + z P₁` over `E((z))`;
* `exists_good_scalar`: rank over `E((z))` is attained at one of any `s + 1` central scalars;
* `move_coords`: **in an affine family `N₀ + ∑_ω λ_ω N_ω`, the coefficients can be moved one at
  a time into any set `T` of more than `s` central scalars, keeping the rank `≥ s`.**
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Cols

variable {R : Type*} [DivisionRing R] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- **A matrix of rank `≥ s` has `s` columns with trivial kernel.** -/
theorem exists_cols (A : Matrix m n R) {s : ℕ} (hs : s ≤ rightRank A) :
    ∃ J : Fin s → n, Function.Injective J ∧
      ∀ v, A.submatrix id J *ᵥ v = 0 → v = 0 := by
  classical
  let col : n → m → R := fun j i => A i j
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' Rᵐᵒᵖ col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = rightRank A := by
    rw [rightRank, range_mulVecRight_eq_span, ← hsp, finrank_span_eq_card hli]
  obtain ⟨e⟩ : Nonempty (Fin s ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard]; exact hs)
  refine ⟨a ∘ e, ha.comp e.injective, fun v hv => ?_⟩
  have hli' := (hli.comp e e.injective)
  rw [Fintype.linearIndependent_iff] at hli'
  funext j
  have := hli' (fun j => MulOpposite.op (v j)) (by
    funext i
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id] at this
    simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Function.comp_apply, col, Pi.zero_apply]
    simpa using this) j
  simpa using this

omit [Fintype m] in
/-- **`s` columns with trivial kernel give rank `≥ s`.** -/
theorem le_rightRank_of_cols (A : Matrix m n R) {s : ℕ} (J : Fin s → n)
    (hJ : ∀ v, A.submatrix id J *ᵥ v = 0 → v = 0) : s ≤ rightRank A := by
  have h1 : rightRank (A.submatrix id J) = s := by
    have := rightRank_add_rightNullity (A.submatrix id J)
    have h0 : rightNullity (A.submatrix id J) = 0 :=
      Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot _).mpr
        (hJ v (mem_rightKer.mp hv)))
    simpa [h0] using this
  rw [← h1]
  refine Submodule.finrank_mono ?_
  rw [range_mulVecRight_eq_span, range_mulVecRight_eq_span]
  exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨J j, rfl⟩)

end Cols

section Move

variable {E : Type*} [DivisionRing E] {L : Type*} [Field L] [Algebra L E]
  {m n : Type*} [Fintype m] [Fintype n]

/-- **Rank at a central scalar is at most the rank over `E((z))`.** -/
theorem le_rank_affZ (P₀ P₁ : Matrix m n E) (α : L) {s : ℕ}
    (h : s ≤ rightRank (P₀ + α • P₁)) : s ≤ rightRank (affZ P₀ P₁) := by
  obtain ⟨J, -, hJ⟩ := exists_cols _ h
  refine le_rightRank_of_cols _ J ?_
  exact ker_affZ_of_ker (P₀.submatrix id J) (P₁.submatrix id J) α hJ

/-- **The rank over `E((z))` is attained at one of any `s + 1` central scalars.** -/
theorem exists_good_scalar (P₀ P₁ : Matrix m n E) {s : ℕ}
    (h : s ≤ rightRank (affZ P₀ P₁)) (T : Finset L) (hT : s < T.card) :
    ∃ α ∈ T, s ≤ rightRank (P₀ + α • P₁) := by
  classical
  obtain ⟨J, -, hJ⟩ := exists_cols _ h
  by_contra hno
  push Not at hno
  have hbad : ∀ α ∈ T, ∃ v, v ≠ 0 ∧ (P₀.submatrix id J + α • P₁.submatrix id J) *ᵥ v = 0 := by
    intro α hα
    by_contra hc
    push Not at hc
    exact (hno α hα).not_ge (le_rightRank_of_cols _ J fun v hv => by
      by_contra hv0; exact hc v hv0 hv)
  have := card_singular_le (P₀.submatrix id J) (P₁.submatrix id J) hJ T hbad
  rw [Fintype.card_fin] at this
  omega

/-- **Moving the coefficients of an affine family into `T`.** -/
theorem move_coords {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N₀ : Matrix m n E)
    (N : Ω → Matrix m n E) {s : ℕ} (T : Finset L) (hT : s < T.card) (lam : Ω → L)
    (h : s ≤ rightRank (N₀ + ∑ ω, lam ω • N ω)) :
    ∃ β : Ω → L, (∀ ω, β ω ∈ T) ∧ s ≤ rightRank (N₀ + ∑ ω, β ω • N ω) := by
  suffices H : ∀ S : Finset Ω, ∀ lam : Ω → L, (∀ ω ∉ S, lam ω ∈ T) →
      s ≤ rightRank (N₀ + ∑ ω, lam ω • N ω) →
      ∃ β : Ω → L, (∀ ω, β ω ∈ T) ∧ s ≤ rightRank (N₀ + ∑ ω, β ω • N ω) from
    H Finset.univ lam (fun ω h => absurd (Finset.mem_univ ω) h) h
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun lam hl h => ⟨lam, fun ω => hl ω (Finset.notMem_empty ω), h⟩
  | insert a S ha ih =>
    intro lam hl h
    let P₀ := N₀ + ∑ ω, Function.update lam a 0 ω • N ω
    have hsplit : ∀ x : L, N₀ + ∑ ω, Function.update lam a x ω • N ω = P₀ + x • N a := by
      intro x
      simp only [P₀, add_assoc]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [Function.update_self, zero_smul, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hω),
        Function.update_of_ne (Finset.ne_of_mem_erase hω)]
    have h1 : s ≤ rightRank (P₀ + lam a • N a) := by
      rw [← hsplit, Function.update_eq_self]; exact h
    obtain ⟨x, hx, hxs⟩ := exists_good_scalar P₀ (N a) (le_rank_affZ P₀ (N a) (lam a) h1) T hT
    refine ih (Function.update lam a x) (fun ω hω => ?_) (by rw [hsplit]; exact hxs)
    by_cases hωa : ω = a
    · subst hωa; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hωa]
      exact hl ω (by simp [hωa, hω])

end Move

end Counting
