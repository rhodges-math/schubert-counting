module

public import SchubertCounting.Paper.CountingPrimeChartColsEq
public import SchubertCounting.Paper.CountingRecoverIndexFP

/-!
# Positions, allowed positions and their ranks, computed

The position of index `e` in the order of §2.6 is found by search over the numbers `i n + j`
(`Counting.PrimeChart.posT`, `Counting.PrimeChart.posT_of`). A position is allowed (in `𝒮`) if
`z⁻¹(i) ≤ z⁻¹(j)` (`Counting.PrimeChart.alw_of`); the rank of an allowed position is the
number of allowed positions before it (`Counting.PrimeChart.alRk_of`), and the allowed position of a
given rank is found by search (`Counting.PrimeChart.alPos_of`, by the general
`Counting.PrimeChart.firstIdx_rank`).
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming FPLinearAlgebra Finset VecVer

attribute [local irreducible] nOf pinv

/-- The number `i n + j` of the position of index `e`, by search. -/
noncomputable def posT (y : List Bool) (e : ℕ) : ℕ :=
  firstIdx (fun t => PV (nOf y) t ∧ prk (nOf y) t = e) (nOf y * nOf y)

/-- The row of the position of index `e`. -/
noncomputable def posRow (y : List Bool) (e : ℕ) : ℕ := posT y e / nOf y

/-- The column of the position of index `e`. -/
noncomputable def posCol (y : List Bool) (e : ℕ) : ℕ := posT y e % nOf y

/-- The position of index `e` is allowed: `z⁻¹(i) ≤ z⁻¹(j)`. -/
def alw (y : List Bool) (e : ℕ) : Prop := pinv y 2 (posRow y e) ≤ pinv y 2 (posCol y e)

/-- Being an allowed position is decidable. -/
noncomputable instance (y : List Bool) : DecidablePred (alw y) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- The number of allowed positions before index `e`. -/
noncomputable def alRk (y : List Bool) (e : ℕ) : ℕ := ((range e).filter (alw y)).card

/-- The number `m` of allowed positions. -/
noncomputable def nAl (y : List Bool) : ℕ := alRk y (numLower (nOf y))

/-- The index of the allowed position of rank `ℓ`, by search. -/
noncomputable def alPos (y : List Bool) (ℓ : ℕ) : ℕ :=
  firstIdx (fun e => alw y e ∧ alRk y e = ℓ) (numLower (nOf y))

/-! ### Searching by rank -/

/-- **The element of a given rank**: searching for an element with property `A` and `r`
elements with `A` before it finds the element of rank `r`. -/
theorem firstIdx_rank (A : ℕ → Prop) [DecidablePred A] {N e₀ : ℕ} (hA : A e₀)
    (he : e₀ < N) :
    firstIdx (fun e => A e ∧ ((range e).filter A).card = ((range e₀).filter A).card) N =
      e₀ := by
  have hlt : firstIdx (fun e => A e ∧ ((range e).filter A).card =
      ((range e₀).filter A).card) N < N := firstIdx_lt_iff.2 ⟨e₀, he, hA, rfl⟩
  obtain ⟨h1, h2⟩ := firstIdx_spec hlt
  set e₁ := firstIdx (fun e => A e ∧ ((range e).filter A).card = ((range e₀).filter A).card) N
  have hmono : ∀ {a b}, a < b → A a → ((range a).filter A).card < ((range b).filter A).card :=
    fun {a b} hab ha => Finset.card_lt_card ⟨Finset.filter_subset_filter _
      (Finset.range_subset_range.2 hab.le), fun hs => by
        have := hs (Finset.mem_filter.2 ⟨Finset.mem_range.2 hab, ha⟩)
        simp at this⟩
  rcases lt_trichotomy e₁ e₀ with h | h | h
  · exact absurd h2 (hmono h h1).ne
  · exact h
  · exact absurd ⟨hA, rfl⟩ (not_of_lt_firstIdx h)

/-! ### Polynomial time -/

variable {X : List Bool → List Bool} {I : List Bool → ℕ}

/-- The numbers of the positions form a polynomial-time family. -/
theorem posT_ufam : UFam posT :=
  UFam.of @fun X I hX hI => UnaryFn.firstIdx_of_iff (p := fun z t => PV (nOf (X z)) t ∧
    prk (nOf (X z)) t = I z) ((nOf_unary hX).mul (nOf_unary hX))
    ((pv_fpPred (nOf_unary (fst_comp hX)) UnaryFn.index).and (FPPred.eq
      (prk_unary (nOf_unary (fst_comp hX)) UnaryFn.index) (hI.comp pairFst_mem_FP)))
    fun z j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Being an allowed position is a polynomial-time predicate. -/
theorem alw_fpPred (hX : X ∈ FP) (hI : UnaryFn I) : FPPred fun z => alw (X z) (I z) :=
  FPPred.le (pinv_unary hX (UnaryFn.const 2) ((posT_ufam.at hX hI).div (nOf_unary hX)))
    (pinv_unary hX (UnaryFn.const 2) ((posT_ufam.at hX hI).mod (nOf_unary hX)))

/-- The ranks among the allowed positions form a polynomial-time family. -/
theorem alRk_ufam : UFam alRk :=
  UFam.of fun hX hI => unary_count' hI (alw_fpPred (fst_comp hX) UnaryFn.index)

/-- The indices of the allowed positions by rank form a polynomial-time family. -/
theorem alPos_ufam : UFam alPos :=
  UFam.of @fun X I hX hI => UnaryFn.firstIdx_of_iff
    (p := fun z e => alw (X z) e ∧ alRk (X z) e = I z)
    (numLower_unary (nOf_unary hX)) ((alw_fpPred (fst_comp hX) UnaryFn.index).and (FPPred.eq
      (alRk_ufam.at (fst_comp hX) UnaryFn.index) (hI.comp pairFst_mem_FP)))
    fun z j _ => by simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-! ### On the input of a triple -/

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n)
include hy hn

/-- **The number of the position of index `e`.** -/
theorem posT_of (e : LowerPos n) : posT y (posIdx n e) = pidx e := by
  have hN := nOf_of u v w hy hn
  unfold posT
  rewrite [hN]
  have hlt : firstIdx (fun t => PV n t ∧ prk n t = (posIdx n e : ℕ)) (n * n) < n * n :=
    firstIdx_lt_iff.2 ⟨pidx e, pidx_lt e, pv_pidx e, (posIdx_val e).symm⟩
  obtain ⟨h1, h2⟩ := firstIdx_spec hlt
  have he : posOf _ hlt h1 = e := (posIdx n).injective (Fin.ext (by
    rw [posIdx_val, pidx_posOf]; exact h2))
  have h3 := congrArg pidx he
  rw [pidx_posOf] at h3
  exact h3

/-- On the input of a triple, the row read at the index of a position is its row. -/
theorem posRow_of (e : LowerPos n) : posRow y (posIdx n e) = e.row.val := by
  rw [posRow, posT_of u v w hy hn, nOf_of u v w hy hn, pidx_div]

/-- On the input of a triple, the column read at the index of a position is its column. -/
theorem posCol_of (e : LowerPos n) : posCol y (posIdx n e) = e.col.val := by
  rw [posCol, posT_of u v w hy hn, nOf_of u v w hy hn, pidx_mod]

/-- **Allowed positions.** -/
theorem alw_of (e : LowerPos n) :
    alw y (posIdx n e) ↔ (Fin.revPerm * w).symm e.row ≤ (Fin.revPerm * w).symm e.col := by
  have hz : ∀ x : Fin n, pinv y 2 x.val = ((Fin.revPerm * w).symm x).val := fun x =>
    pinv_of u v w hy hn 2 x.isLt
  rw [alw, posRow_of u v w hy hn, posCol_of u v w hy hn, hz, hz, Fin.le_def]

omit hy hn in
/-- The rank of an allowed position is the number of allowed positions below it. -/
theorem allowedRank_card (f : AllowedPos (Fin.revPerm * w)) :
    allowedRank f = (univ.filter (· < f)).card := by
  unfold allowedRank; exact orderIso_val _ f

/-- **The rank of an allowed position** is the number of allowed positions before it. -/
theorem alRk_of (f : AllowedPos (Fin.revPerm * w)) :
    alRk y ((posIdx n) (Subtype.val f : LowerPos n)) = allowedRank f := by
  rw [allowedRank_card]
  refine (card_bij (fun f' _ => ((posIdx n) (Subtype.val f' : LowerPos n) : ℕ))
    (fun f' hf' => ?_) (fun a _ b _ h => Subtype.ext ((posIdx n).injective (Fin.ext h)))
    (fun e he => ?_)).symm
  · have hf'' : f' < f := (mem_filter.1 hf').2
    exact mem_filter.2 ⟨mem_range.2 ((posIdx n).lt_iff_lt.2 hf''),
      (alw_of u v w hy hn _).2 f'.2⟩
  · obtain ⟨he1, he2⟩ := mem_filter.1 he
    have heN : e < numLower n := (mem_range.1 he1).trans (posIdx n f.1).isLt
    have hal := (alw_of u v w hy hn ((posIdx n).symm ⟨e, heN⟩)).1 (by simpa using he2)
    refine ⟨⟨_, hal⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
    change (posIdx n).symm ⟨e, heN⟩ < f.1
    rw [← (posIdx n).lt_iff_lt, OrderIso.apply_symm_apply, Fin.lt_def]
    exact mem_range.1 he1

/-- **The allowed position of a given rank.** -/
theorem alPos_of (f : AllowedPos (Fin.revPerm * w)) :
    alPos y (allowedRank f) = (posIdx n) (Subtype.val f : LowerPos n) := by
  rw [alPos, ← alRk_of u v w hy hn f, nOf_of u v w hy hn]
  exact firstIdx_rank (alw y) ((alw_of u v w hy hn _).2 f.2) (posIdx n f.1).isLt

end Counting.PrimeChart
