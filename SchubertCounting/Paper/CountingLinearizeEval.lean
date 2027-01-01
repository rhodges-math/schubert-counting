module

public import SchubertCounting.Paper.CountingLinearizeMatrix

/-! # The size of `Lin(Σ)` and its pencil at `End_K(𝔄)` (Lemma 6.6, first part)

Each factor of (6.1) gives at most `n - 1` updates, so `Lin(Σ)` has `t ≤ N + (n - 1)(m_F + m_G)`
unknowns, and equally many equations since `M + ℓ(w) = N`. With `𝔅 = End_K(𝔄)`,
`Z_i(s) = xᵢ s` and `Z_{m_F+j}(s) = s yⱼ`, the evaluation `A(Z)` of the pencil of
Construction 6.4 is the matrix of the `K`-linear map given by the left-hand sides of (6.5).

* `length_upds_le`: the number of updates is at most `(n - 1)(m_F + m_G)`.
* `card_unk`, `card_eqn`: `t = N + (number of updates)` unknowns and equations.
* `endZ`: the endomorphisms `Z`.
* `lhsLin_eq_eval`: `A(Z)` is the matrix of the map of (6.5).
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence

noncomputable section

variable {n mF mG : ℕ}

/-- Step (i) for one factor has at most `n - 1` updates. -/
theorem length_rowUpds_le (F : Fin mF → Fin n × Fin n) (i : Fin mF) :
    (rowUpds (mG := mG) F i).length ≤ n - 1 := by
  have hn : 0 < n := (F i).1.pos
  have hlt : (rowUpds (mG := mG) F i).length < n := by
    rw [rowUpds, List.length_filterMap_eq_countP]
    refine lt_of_lt_of_eq (List.countP_lt_length_iff.2
      ⟨(⟨n - 1, by omega⟩ : Fin n), List.mem_finRange _, ?_⟩) List.length_finRange
    · rw [dite_eq_right (fun h => by
        have h1 := h.1
        have h2 := h.2
        rw [Fin.lt_def] at h1
        rw [Fin.le_def] at h2
        have := (F i).1.isLt
        simp only at h2
        omega)]
      rfl
  omega

/-- Step (ii) for one factor has at most `n - 1` updates. -/
theorem length_colUpds_le (G : Fin mG → Fin n × Fin n) (j : Fin mG) :
    (colUpds (mF := mF) G j).length ≤ n - 1 := by
  have hn : 0 < n := (G j).1.pos
  have hlt : (colUpds (mF := mF) G j).length < n := by
    rw [colUpds, List.length_filterMap_eq_countP]
    refine lt_of_lt_of_eq (List.countP_lt_length_iff.2
      ⟨(⟨0, hn⟩ : Fin n), List.mem_finRange _, ?_⟩) List.length_finRange
    · rw [dite_eq_right (fun h => by
        have h1 := h.1
        have h2 := h.2
        rw [Fin.lt_def] at h1
        rw [Fin.le_def] at h2
        simp only at h2
        omega)]
      rfl
  omega

private theorem length_flatMap_le' {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (h : ∀ e, (f e).length ≤ k) : (L.flatMap f).length ≤ k * L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simpa [Nat.mul_succ, Nat.add_comm] using Nat.add_le_add (h e) ih

/-- **The number of updates** is at most `(n - 1)(m_F + m_G)`. -/
theorem length_upds_le (F : Fin mF → Fin n × Fin n) (G : Fin mG → Fin n × Fin n) :
    (upds F G).length ≤ (n - 1) * (mF + mG) := by
  have h1 := length_flatMap_le' (List.finRange mF) (rowUpds (mG := mG) F) (n - 1)
    (length_rowUpds_le F)
  have h2 := length_flatMap_le' (List.finRange mG) (colUpds (mF := mF) G) (n - 1)
    (length_colUpds_le G)
  rw [List.length_finRange] at h1 h2
  rw [upds, List.length_append, Nat.mul_add]
  omega

/-- The unknowns: the `N` entries `g_ab` and one for each update. -/
theorem card_unk (U : List (Upd n mF mG)) : Fintype.card (Unk U) = numLower n + U.length := by
  simp [Unk, numLower]

/-- `M + ℓ(w) = N`: the anchor equations and the prescribed zeros are `N` equations. -/
theorem card_allowed_add_zero (z : Equiv.Perm (Fin n)) :
    Fintype.card (AllowedPos z) + Fintype.card (ZeroPos z) = numLower n := by
  classical
  have h1 : Fintype.card (ZeroPos z) =
      Fintype.card (LowerPos n) - Fintype.card (AllowedPos z) :=
    Fintype.card_subtype_compl (fun p : LowerPos n => z.symm p.row ≤ z.symm p.col)
  have h2 : Fintype.card (AllowedPos z) ≤ Fintype.card (LowerPos n) :=
    Fintype.card_subtype_le _
  rw [numLower]
  omega

/-- **`Lin(Σ)` has as many equations as unknowns.** -/
theorem card_eqn (z : Equiv.Perm (Fin n)) (U : List (Upd n mF mG)) :
    Fintype.card (Eqn z U) = numLower n + U.length := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, ← card_allowed_add_zero z]
  omega

variable {𝔄 : Type*} [Ring 𝔄] (K : Type*) [Field K] [Algebra K 𝔄]

/-- **The endomorphisms `Z`** of Lemma 6.6: `Z_i(s) = xᵢ s` and `Z_{m_F+j}(s) = s yⱼ`. -/
def endZ (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) : Fin mF ⊕ Fin mG → Module.End K 𝔄 :=
  Sum.elim (fun i => LinearMap.mulLeft K (x i)) fun j => LinearMap.mulRight K (y j)

variable {K}

/-- The entries of an evaluation at endomorphisms. -/
theorem evalOverRing_end_apply {ι i j : Type*} [Fintype ι] (C : Option ι → Matrix i j K)
    (Z : ι → Module.End K 𝔄) (e : i) (u : j) (s : 𝔄) :
    evalOverRing (algebraMap K (Module.End K 𝔄)) C Z e u s =
      C none e u • s + ∑ l, C (some l) e u • Z l s := by
  simp only [evalOverRing, LinearMap.add_apply, Module.algebraMap_end_apply,
    LinearMap.sum_apply, mul_apply_eq_comp]

/-- The term of the variable in an update equation. -/
private theorem letterSign_smul (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) (l : Fin mF ⊕ Fin mG)
    (s : 𝔄) : letterSign K l • endZ K x y l s = letterTerm x y l s := by
  rcases l with i | j
  · simp [letterSign, endZ, letterTerm]
  · simp [letterSign, endZ, letterTerm]

/-- **`A(Z)` is the matrix of the left-hand sides of (6.5)** (Lemma 6.6): at values `v` of the
unknowns, equation `e` evaluates to `Σ_u A(Z)_{e,u}(v_u)`, for `𝔅 = End_K(𝔄)` and the
endomorphisms `Z` of `endZ`. -/
theorem lhsLin_eq_eval (x : Fin mF → 𝔄) (y : Fin mG → 𝔄) {z : Equiv.Perm (Fin n)}
    (I : AllowedPos z → LowerPos n) (U : List (Upd n mF mG)) (v : Unk U → 𝔄) (e : Eqn z U) :
    lhsLin K x y I U v e =
      ∑ u, evalOverRing (algebraMap K (Module.End K 𝔄)) (coeffs K I U) (endZ K x y) e u (v u) := by
  simp only [evalOverRing_end_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  change lhs x y I U v e = _
  rcases e with (f | k) | p
  · simp [coeffs, coeffEntry, lhs]
  · have hs : ∀ l : Fin mF ⊕ Fin mG, (∑ u : Unk U, coeffs K I U (some l) (.inl (.inr k)) u •
        endZ K x y l (v u)) = if (U[k.val]'k.2).letter = l then
          letterTerm x y l (v (hold U k (U[k.val]'k.2).src)) else 0 := by
      intro l
      simp only [coeffs, coeffEntry, ite_smul, zero_smul]
      by_cases hl : (U[k.val]'k.2).letter = l
      · simp only [hl, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
        exact letterSign_smul x y l _
      · simp [hl]
    simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [coeffs, coeffEntry, lhs, sub_smul, ite_smul, Finset.sum_sub_distrib]
  · simp [coeffs, coeffEntry, lhs]

end

end Counting.Linearize
