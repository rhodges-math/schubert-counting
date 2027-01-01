module

public import SchubertCounting.Paper.CountingFPCanonKernel
public import SchubertCounting.SkewFields.CanonicalCompute
public import SchubertCounting.SkewFields.CanonicalRounds

/-!
# Rounds of the canonical form by span tests

Round `k` of the full canonical form selects, among the empty word and the one-letter
extensions of the words selected in round `k - 1`, the words whose derivative is not in the span
of the derivatives of the earlier candidates (`Counting.CanonFP.mem_canonUpTo_iff_cand`); the
result is the set `SkewFields.canonUpTo` of round `k`. Its derivatives are linearly independent,
so it has at most `hankelRank f` members (`Counting.CanonFP.ncard_le_of_linearIndependent`).
Derivatives of a representation are tested on the vectors `X α M_w` of the suffix computation
(`Counting.CanonFP.vecW_mem_span_iff`).
-/

@[expose] public section

namespace Counting

namespace CanonFP

open SkewFields Matrix Submodule

section Rounds

variable {A K : Type} [Field K] {f : List A → K} {r : List A → List A → Prop}

/-- The candidates of a round after the words `T`: the empty word and the one-letter
extensions of the members of `T`. -/
def IsCand (T : List (List A)) (x : List A) : Prop := x = [] ∨ ∃ q ∈ T, ∃ ℓ, x = q ++ [ℓ]

/-- **A round of selection**: if the candidates after `T` contain the words
selected at bound `k` and have length at most `k`, the selected words are the candidates whose
derivative is not in the span of the derivatives at earlier candidates. -/
theorem mem_canonUpTo_iff_cand [Fintype A] [DecidableEq A] [IsStrictTotalOrder (List A) r]
    {k : ℕ} {T : List (List A)} (hsub : ∀ p ∈ canonUpTo f r k, IsCand T p)
    (hlen : ∀ q ∈ T, q.length + 1 ≤ k) (x : List A) :
    x ∈ canonUpTo f r k ↔ IsCand T x ∧ (fun s => f (x ++ s)) ∉
      span K ((fun q s => f (q ++ s)) '' {y | IsCand T y ∧ r y x}) := by
  classical
  have hmem : ∀ y, y ∈ roundCands (Finset.univ : Finset A).toList r T ↔ IsCand T y := fun y => by
    rw [mem_roundCands, IsCand]
    simp
  have hC := pairwise_roundCands (letters := (Finset.univ : Finset A).toList) (r := r) T
  rw [← mem_firstIndep_iff_canonUpTo hC (fun p hp => (hmem p).2 (hsub p hp)) (fun q hq => by
      rcases (hmem q).1 hq with rfl | ⟨q', hq', ℓ, rfl⟩
      · simp
      · have := hlen q' hq'; simp; omega) x,
    mem_firstIndep_iff _ (fun a b h => asymm_of r h) _ hC, bot_sup_eq, hmem]
  have e : {y | y ∈ roundCands (Finset.univ : Finset A).toList r T ∧ r y x} =
      {y | IsCand T y ∧ r y x} := Set.ext fun y => by simp only [Set.mem_ofPred_eq, hmem]
  rw [e]

/-- The candidates of round `j + 1` after the words of round `j`. -/
theorem cand_of_canonUpTo_succ (hR : ∀ u v w, r u v → r (u ++ w) (v ++ w)) {j : ℕ}
    {T : List (List A)} (hT : ∀ q, q ∈ T ↔ q ∈ canonUpTo f r j) :
    ∀ p ∈ canonUpTo f r (j + 1), IsCand T p := fun p hp => by
  rcases canonUpTo_succ_cases hR hp with h | ⟨q, hq, ℓ, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, (hT q).2 hq, ℓ, rfl⟩

/-- The candidates of round `0`. -/
theorem cand_of_canonUpTo_zero : ∀ p ∈ canonUpTo f r 0, IsCand [] p := fun _ hp =>
  Or.inl (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hp.1))

/-- The derivatives at the words selected at bound `k` are linearly independent. -/
theorem linearIndependent_canonUpTo [IsStrictTotalOrder (List A) r] (k : ℕ) :
    LinearIndependent K (fun p : canonUpTo f r k => fun s => f (p.1 ++ s)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨j, hj, hjt⟩ := exists_top_of_trichotomous (R := fun a b : canonUpTo f r k => r a.1 b.1)
    (fun a b c h1 h2 => _root_.trans h1 h2)
    (fun a b => by
      rcases trichotomous_of r a.1 b.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h))
    (s.filter fun i => g i ≠ 0) ⟨i, by simp [hi, hne]⟩
  rw [Finset.mem_filter] at hj
  apply j.2.2
  rw [← Finset.add_sum_erase s _ hj.1] at hg
  have hmem : ∑ x ∈ s.erase j, g x • (fun s => f (x.1 ++ s)) ∈
      span K ((fun q s => f (q ++ s)) '' {q | q.length ≤ k ∧ r q j.1}) := by
    refine Submodule.sum_mem _ fun c hc => ?_
    by_cases hgc : g c = 0
    · rw [hgc, zero_smul]; exact zero_mem _
    · refine smul_mem _ _ (subset_span ⟨c.1, ⟨c.2.1, ?_⟩, rfl⟩)
      exact hjt c (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hc, hgc⟩)
        (Finset.ne_of_mem_erase hc)
  have : (fun s => f (j.1 ++ s)) = -(g j)⁻¹ • ∑ x ∈ s.erase j, g x • (fun s => f (x.1 ++ s)) := by
    have h2 : g j • (fun s => f (j.1 ++ s)) = -∑ x ∈ s.erase j, g x • (fun s => f (x.1 ++ s)) :=
      eq_neg_of_add_eq_zero_left hg
    rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hj.2, one_smul]
  rw [this]
  exact smul_mem _ _ hmem

/-- **Few independent derivatives**: a set of words with linearly independent derivatives is
finite, with at most `hankelRank f` members. -/
theorem ncard_le_of_linearIndependent {S : Set (List A)}
    (hS : LinearIndependent K (fun p : S => fun s => f (p.1 ++ s))) {D : ℕ}
    (hD : hankelRank f ≤ D) : S.Finite ∧ S.ncard ≤ D := by
  let v : S → derivSpan f := fun p => ⟨wordDeriv f p.1, wordDeriv_mem_derivSpan f p.1⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp (derivSpan f).subtype hS
  have h1 : Cardinal.mk S ≤ D := hv.cardinal_le_rank.trans hD
  have hfin : S.Finite := Cardinal.mk_set_lt_aleph0_iff.1
    (h1.trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨hfin, ?_⟩
  have := hfin.fintype
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [Cardinal.mk_fintype] at h1
  exact_mod_cast h1

end Rounds

section Vectors

variable {K : Type} [Field K] [DecidableEq K] {g R : ℕ} (P : LinRep K (Fin g × Bool) (Fin R))

/-- The vector of a word: `X α M_w` for the matrix `X` of `R` steps of the suffix computation. -/
def vecW (w : List (Fin g × Bool)) : Fin R → K := kMap (kRun P R) (P.start ᵥ* P.mat w)

omit [DecidableEq K] in
/-- The derivative of a represented function at `w` is the function of the row `α M_w`. -/
theorem deriv_eq_derivMap (w : List (Fin g × Bool)) :
    (fun s => P.eval (w ++ s)) = derivMap P.trans P.term (P.start ᵥ* P.mat w) := by
  rw [show P.mat w = (w.map P.trans).prod from rfl, derivMap_row]
  funext s
  rw [LinRep.eval, dotProduct_mulVec]
  rfl

/-- **Vectors test derivatives**: the vector of `y` is in the span of the vectors of `S` exactly
when the derivative at `y` is in the span of the derivatives at `S`. -/
theorem vecW_mem_span_iff (S : Set (List (Fin g × Bool))) (y : List (Fin g × Bool)) :
    vecW P y ∈ span K (vecW P '' S) ↔
      (fun s => P.eval (y ++ s)) ∈ span K ((fun q s => P.eval (q ++ s)) '' S) := by
  have e1 : vecW P '' S = kMap (kRun P R) '' ((fun w => P.start ᵥ* P.mat w) '' S) := by
    rw [Set.image_image]; rfl
  have e2 : (fun q s => P.eval (q ++ s)) '' S =
      derivMap P.trans P.term '' ((fun w => P.start ᵥ* P.mat w) '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun w _ => deriv_eq_derivMap P w
  rw [e1, e2, deriv_eq_derivMap]
  exact ⟨fun h => mem_span_image_of_ker_eq _ _ (ker_kMap P).symm h,
    fun h => mem_span_image_of_ker_eq _ _ (ker_kMap P) h⟩

end Vectors

end CanonFP

end Counting
