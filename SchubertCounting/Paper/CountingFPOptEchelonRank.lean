module

public import SchubertCounting.Paper.CountingFPImpRank

/-!
# Rank tests on initial rows

A prefix keeps the original matrix shape and zeroes the subsequent rows. Its rank increases
by at most one when one row is appended. It increases precisely when that row is outside
the left span of the earlier rows.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix Module SkewFields

variable {D : Type*} [DivisionRing D] {n k : ℕ}

/-- The first `t` rows of a matrix, padded with zero rows. -/
def rowPrefix (B : Matrix (Fin n) (Fin k) D) (t : ℕ) : Matrix (Fin n) (Fin k) D :=
  fun i j => if i.val < t then B i j else 0

/-- Rank of the first `t` rows. -/
noncomputable def rowPrefixRank (B : Matrix (Fin n) (Fin k) D) (t : ℕ) : ℕ :=
  rightRank (rowPrefix B t)

/-- Left span of the first `t` rows. -/
def rowPrefixSpan (B : Matrix (Fin n) (Fin k) D) (t : ℕ) : Submodule D (Fin k → D) :=
  Submodule.span D (B.row '' {i | i.val < t})

/-- At the next row the left span acquires at most one generator. -/
theorem rowPrefixSpan_succ (B : Matrix (Fin n) (Fin k) D) (i : Fin n) :
    rowPrefixSpan B (i.val + 1) = rowPrefixSpan B i.val ⊔ D ∙ B.row i := by
  have he : {j : Fin n | j.val < i.val + 1} = insert i {j | j.val < i.val} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hj
      by_cases hlt : j.val < i.val
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext (by omega))
    · rintro (rfl | h)
      · omega
      · omega
  simp only [rowPrefixSpan, he, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Evaluation of a row on a column is left-linear in the row. -/
private def rowEval (x : Fin k → D) : (Fin k → D) →ₗ[D] D where
  toFun r := dotProduct r x
  map_add' u v := add_dotProduct u v x
  map_smul' a r := by
    change (∑ j, (a * r j) * x j) = a * ∑ j, r j * x j
    simp only [Finset.mul_sum, mul_assoc]

/-- A column annihilating a family of rows also annihilates their left span. -/
theorem rowEval_zero_of_mem_span {B : Matrix (Fin n) (Fin k) D} {S : Set (Fin n)}
    {x v : Fin k → D} (hv : v ∈ Submodule.span D (B.row '' S))
    (hz : ∀ i ∈ S, dotProduct (B.row i) x = 0) : dotProduct v x = 0 := by
  have hle : Submodule.span D (B.row '' S) ≤ LinearMap.ker (rowEval x) :=
    Submodule.span_le.mpr fun _ ⟨i, hi, he⟩ => he ▸ hz i hi
  exact hle hv

/-- The right kernel of the padded prefix is cut out by exactly the retained rows. -/
theorem mem_rightKer_rowPrefix {B : Matrix (Fin n) (Fin k) D} {t : ℕ} {x : Fin k → D} :
    x ∈ rightKer (rowPrefix B t) ↔ ∀ i : Fin n, i.val < t → dotProduct (B.row i) x = 0 := by
  have he (i : Fin n) : (rowPrefix B t *ᵥ x) i =
      if i.val < t then dotProduct (B.row i) x else 0 := by
    by_cases hi : i.val < t <;> simp [mulVec, dotProduct, rowPrefix, hi]
  rw [mem_rightKer, funext_iff]
  simp only [he, Pi.zero_apply, ite_eq_right_iff]

/-- An empty prefix has rank zero. -/
theorem rowPrefixRank_zero (B : Matrix (Fin n) (Fin k) D) : rowPrefixRank B 0 = 0 := by
  have h : rowPrefix B 0 = 0 := by ext; simp [rowPrefix]
  rw [rowPrefixRank, h, rightRank]
  have hz : mulVecRight (0 : Matrix (Fin n) (Fin k) D) = 0 := by
    ext x i; simp [mulVecRight_apply]
  rw [hz, LinearMap.range_zero, finrank_bot]

/-- Once every row has been read the prefix has the original rank. -/
theorem rowPrefixRank_full (B : Matrix (Fin n) (Fin k) D) :
    rowPrefixRank B n = rightRank B := by
  have h : rowPrefix B n = B := by ext i j; simp [rowPrefix, i.isLt]
  rw [rowPrefixRank, h]

private theorem prefixKer_anti (B : Matrix (Fin n) (Fin k) D) {t u : ℕ} (h : t ≤ u) :
    rightKer (rowPrefix B u) ≤ rightKer (rowPrefix B t) :=
  fun _ hx => mem_rightKer_rowPrefix.mpr fun i hi =>
    mem_rightKer_rowPrefix.mp hx i (hi.trans_le h)

private theorem rank_eq_of_ker_eq {ι η : Type*} {A : Matrix ι (Fin k) D}
    {C : Matrix η (Fin k) D} (h : rightKer A = rightKer C) : rightRank A = rightRank C := by
  have hA := rightRank_add_rightNullity A
  have hC := rightRank_add_rightNullity C
  have he : rightNullity A = rightNullity C :=
    congrArg (fun P : Submodule Dᵐᵒᵖ (Fin k → D) => finrank Dᵐᵒᵖ P) h
  omega

/-- Prefix ranks are nondecreasing. -/
theorem rowPrefixRank_mono (B : Matrix (Fin n) (Fin k) D) : Monotone (rowPrefixRank B) := by
  intro t u h
  have hspan := Submodule.finrank_mono (prefixKer_anti B h)
  have ht := rightRank_add_rightNullity (rowPrefix B t)
  have hu := rightRank_add_rightNullity (rowPrefix B u)
  simp only [rightNullity] at ht hu
  unfold rowPrefixRank
  omega

private theorem prefixKer_step (B : Matrix (Fin n) (Fin k) D) (i : Fin n) :
    rightKer (rowPrefix B (i.val + 1)) =
      rightKer (.fromRows (rowPrefix B i.val) (Matrix.of fun _ : Unit => B.row i)) := by
  rw [FPNormRank.rightKer_fromRows]
  apply SetLike.ext
  intro x
  change x ∈ rightKer (rowPrefix B (i.val + 1)) ↔
    x ∈ rightKer (rowPrefix B i.val) ∧ x ∈ rightKer (Matrix.of fun _ : Unit => B.row i)
  simp only [mem_rightKer_rowPrefix]
  constructor
  · intro h
    refine ⟨fun j hj => h j (by omega), mem_rightKer.mpr ?_⟩
    funext u
    exact h i (by omega)
  · rintro ⟨h, hi⟩ j hj
    by_cases hlt : j.val < i.val
    · exact h j hlt
    · have hj' : j = i := Fin.ext (by omega)
      subst j
      exact congrFun (mem_rightKer.mp hi) ()

/-- Reading one row can increase the rank by at most one. -/
theorem rowPrefixRank_step (B : Matrix (Fin n) (Fin k) D) (i : Fin n) :
    rowPrefixRank B (i.val + 1) ≤ rowPrefixRank B i.val + 1 := by
  let C : Matrix Unit (Fin k) D := Matrix.of fun _ => B.row i
  have hr := rank_eq_of_ker_eq (prefixKer_step B i)
  change rightRank (rowPrefix B (i.val + 1)) = rightRank (.fromRows (rowPrefix B i.val) C) at hr
  rw [rowPrefixRank, rowPrefixRank, hr, FPNormRank.rightRank_fromRows]
  have hdim : finrank Dᵐᵒᵖ (Unit → D) = 1 := by rw [finrank_columns, Fintype.card_unit]
  exact Nat.add_le_add_left ((Submodule.finrank_le _).trans hdim.le) _

private theorem eval_eq_dotProduct (f : (Fin k → D) →ₗ[D] D) (r : Fin k → D) :
    dotProduct r (fun j => f (Pi.single j 1)) = f r := by
  calc dotProduct r (fun j => f (Pi.single j 1)) = ∑ j, f (Pi.single j (r j)) := by
        apply Finset.sum_congr rfl
        intro j _
        have hs : Pi.single j (r j) = r j • Pi.single j (1 : D) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hs, map_smul, smul_eq_mul]
    _ = f r := by rw [← map_sum, Finset.univ_sum_single]

/-- **The prefix rank test detects the first independent rows.** It increases exactly when
the new row does not belong to the left span of its predecessors. -/
theorem rowPrefixRank_jump_iff (B : Matrix (Fin n) (Fin k) D) (i : Fin n) :
    rowPrefixRank B i.val < rowPrefixRank B (i.val + 1) ↔
      B.row i ∉ rowPrefixSpan B i.val := by
  have hanti := prefixKer_anti B (Nat.le_succ i.val)
  constructor
  · intro h hmem
    have hker : rightKer (rowPrefix B (i.val + 1)) = rightKer (rowPrefix B i.val) := by
      refine le_antisymm hanti fun x hx => mem_rightKer_rowPrefix.mpr fun j hj => ?_
      have hvanish := mem_rightKer_rowPrefix.mp hx
      by_cases hj' : j.val < i.val
      · exact hvanish j hj'
      · have he : j = i := Fin.ext (by omega)
        subst j
        exact rowEval_zero_of_mem_span hmem hvanish
    exact h.ne (rank_eq_of_ker_eq hker).symm
  · intro h
    obtain ⟨f, hfi, hf⟩ := Submodule.exists_le_ker_of_notMem h
    let x : Fin k → D := fun j => f (Pi.single j 1)
    have he (r : Fin k → D) : dotProduct r x = f r := eval_eq_dotProduct f r
    have hx : x ∈ rightKer (rowPrefix B i.val) := by
      refine mem_rightKer_rowPrefix.mpr fun j hj => ?_
      rw [he]
      exact hf (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hn : x ∉ rightKer (rowPrefix B (i.val + 1)) := by
      intro hz
      have hzero := mem_rightKer_rowPrefix.mp hz i (Nat.lt_succ_self _)
      exact hfi ((he _).symm.trans hzero)
    have hlt : rightKer (rowPrefix B (i.val + 1)) < rightKer (rowPrefix B i.val) :=
      lt_of_le_not_ge hanti fun hincl => hn (hincl hx)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    have h0 := rightRank_add_rightNullity (rowPrefix B i.val)
    have h1 := rightRank_add_rightNullity (rowPrefix B (i.val + 1))
    simp only [rightNullity] at h0 h1
    unfold rowPrefixRank
    omega

end Counting.OptFP
