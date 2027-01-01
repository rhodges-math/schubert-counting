module

public import SchubertCounting.Paper.CountingAnchorBlockAccept
public import SchubertCounting.Paper.CountingMembershipGood
public import SchubertCounting.Paper.CountingMembershipFPCheck
public import SchubertCounting.Paper.CountingConsistencyTestRankOne
public import SchubertCounting.Paper.CountingConsistencyTestTriple
public import SchubertCounting.Paper.CountingConsistencyBasis

/-!
# Theorem 6.16: the admissibility test

On the encoding of a triple, a label and a strictly Monge basis `ω` given in binary, the
algorithm of §6.4 checks that the triple is a balanced triple with `u ≤ w` and `v ≤ w`, that
the label is a label of `w`, and runs the test of Lemma 6.10 and Corollary 6.13
(`AnchorBlock.BlockTestAccepts`). For `n = 1` there are no parameters and every label is
consistent.

* `anchorPencilTest`: the language of the algorithm.
* `anchorPencilTest_mem_P`: it is decided in polynomial time.
* `consistencyBasisInP_anchorPencil`: **Theorem 6.16**.
* `consistencyInP_anchorPencil`: Theorem 6.16 for the basis (6.18).
-/

@[expose] public section

namespace Counting.AnchorPencil

open Complexity Encodings Sandwich BruhatIntervals.TypeA LinearProgramming

/-- The balance and Bruhat guards: `ℓ(w) = ℓ(u) + ℓ(v)`, `u ≤ w` and `v ≤ w`. -/
def TripleGuards (x : List Bool) : Prop :=
  invCount x 2 = invCount x 0 + invCount x 1 ∧ BruhatTest x 0 ∧ BruhatTest x 1

/-- Acceptance by the algorithm of Theorem 6.16 on `z = ⟨⟨triple, label⟩, basis⟩`. -/
def AnchorPencilAccepts (z : List Bool) : Prop :=
  ValidPermutationTriple (icode (pairFst (pairFst z))) ∧
    (rk (pairFst (pairFst z)) = 1 ∨ TripleGuards (pairFst (pairFst z)) ∧
      LabelChecks (pairFst (pairFst z)) (pairSnd (pairFst z)) ∧ AnchorBlock.BlockTestAccepts z)

/-- The language of the algorithm of Theorem 6.16. -/
def anchorPencilTest : Language := {y | AnchorPencilAccepts y}

/-- **The algorithm of Theorem 6.16 runs in polynomial time.** -/
theorem anchorPencilTest_mem_P : anchorPencilTest ∈ P := by
  have hX : (fun z : List Bool => pairFst (pairFst z)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hD : (fun z : List Bool => pairSnd (pairFst z)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hCheck := Cobham.appendFn_mem_FP ((hWidth_unary hX).replicate_mem_FP false) hD
  have valid := validPermutationTriple_fpPred.comp (icode_comp hX)
  have balanced := FPPred.eq (invCount_unary hX (UnaryFn.const 2))
    ((invCount_unary hX (UnaryFn.const 0)).add (invCount_unary hX (UnaryFn.const 1)))
  have bruhat := (bruhatTest_fpPred hX (UnaryFn.const 0)).and
    (bruhatTest_fpPred hX (UnaryFn.const 1))
  have shape := (anchorsOK_fpPred hX hCheck).and
    ((magBound_fpPred hX hCheck).and (indexOK_fpPred hX hCheck))
  exact RelativizedClasses.mem_P_of_fpPred
    ((valid.and ((FPPred.eq (rk_unary hX) (UnaryFn.const 1)).or
      ((balanced.and bruhat).and (shape.and AnchorBlock.blockTestAccepts_fpPred)))).of_iff
      fun _ => Iff.rfl)

private theorem anchorPencilTest_iff_of_eq {x : List Bool}
    (hValid : ValidPermutationTriple (icode x)) {m : ℕ} (hm : rk x = m)
    (u v w : Equiv.Perm (Fin m))
    (hperm : ∀ k i, (perm x hValid k i).val = (![u, v, w] k (Fin.cast hm i)).val)
    (hx0 : x = tripleCode u v w) (hm0 : 0 < m) (h1 : m ≠ 1)
    (hbal : (permutationCoxeterSystem m).length w =
      (permutationCoxeterSystem m).length u + (permutationCoxeterSystem m).length v)
    (hu : (permutationCoxeterSystem m).BruhatLE u w)
    (hw : (permutationCoxeterSystem m).BruhatLE v w)
    {j : LowerPos m → LowerPos m} (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ)
    (ω : LowerPos m → Fin (numLower m) → ℚ) (hω : LinearIndependent ℚ ω)
    (hmo : IsStrictMonge ω) :
    pair (pair (tripleCode u v w) (labelCode j E)) (basisCode ω) ∈ anchorPencilTest ↔
      Label.ofData j E ∈ consistentLabels (Fin.revPerm * u) (Fin.revPerm * v)
        (Fin.revPerm * w) ω := by
  subst hm
  have e0 : perm x hValid 0 = u := Equiv.ext fun i => Fin.ext (by simpa using hperm 0 i)
  have e1 : perm x hValid 1 = v := Equiv.ext fun i => Fin.ext (by simpa using hperm 1 i)
  have e2 : perm x hValid 2 = w := Equiv.ext fun i => Fin.ext (by simpa using hperm 2 i)
  subst e0 e1 e2
  have hb : invCount x 2 = invCount x 0 + invCount x 1 := by
    have h0 : invCount x 0 = _ := invCount_eq_length hValid 0
    have h1 : invCount x 1 = _ := invCount_eq_length hValid 1
    have h2 : invCount x 2 = _ := invCount_eq_length hValid 2
    omega
  have hx : TripleOK x :=
    ⟨hValid, h1, hb, (bruhatTest_iff hValid 0).2 hu, (bruhatTest_iff hValid 1).2 hw⟩
  have hn2 : 2 ≤ rk x := by omega
  have hacc (hL : (Label.ofData j E).IsLabel (Fin.revPerm * perm x hValid 2)) :
      AnchorBlock.BlockTestAccepts (pair (pair x (labelCode j E)) (basisCode ω)) ↔
        IsConsistent (Fin.revPerm * perm x hValid 0) (Fin.revPerm * perm x hValid 1)
          (Fin.revPerm * perm x hValid 2) ω (Label.ofData j E) := by
    have h := AnchorBlock.blockTestAccepts_iff _ _ _ hn2 hbal hu hw j E hL ω hω hmo
    rw [← hx0] at h
    exact h
  rw [mem_consistentLabels]
  change AnchorPencilAccepts _ ↔ _
  rw [AnchorPencilAccepts, pairFst_pair, pairFst_pair, pairSnd_pair, ← hx0]
  constructor
  · rintro ⟨_, hrank | ⟨_, hShape, hAcc⟩⟩
    · exact (hx.rank_ne hrank).elim
    · have hL := (labelChecks_iff hx E hj1 hj2).1 hShape
      exact ⟨hL, (hacc hL).1 hAcc⟩
  · rintro ⟨hL, hc⟩
    exact ⟨hValid, .inr ⟨⟨hb, hx.bruhat_left, hx.bruhat_right⟩,
      (labelChecks_iff hx E hj1 hj2).2 hL, (hacc hL).2 hc⟩⟩

/-- In rank one every label is consistent for every `ω`. -/
private theorem isConsistent_one_basis {a a' z : Equiv.Perm (Fin 1)}
    {L : Label 1 (numParams a a' z)} (hL : L.IsLabel z) {b : ℕ} (ω : LowerPos 1 → Fin b → ℚ) :
    IsConsistent a a' z ω L := by
  refine ⟨by rw [anchorDet_one]; exact one_ne_zero, fun e f => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · have h1 : cramerNum a a' z L e f ≠ 0 := by rw [cramerNum_one]; exact one_ne_zero
    simp only [hatVal, h1, ↓reduceIte]
    rw [monoVal_eq hL, Subsingleton.elim (anchorRows z L f) e, cramerNum_one, anchorDet_one,
      sub_self, zero_add, sub_self, toLex_zero, WithTop.coe_zero]
  · exact absurd (Subsingleton.elim _ _) h

/-- **The algorithm of Theorem 6.16 decides consistency** for every strictly Monge basis `ω`
given in binary. -/
theorem anchorPencilTest_decides : DecidesConsistencyBasis anchorPencilTest := by
  intro n u v w hn hbal hu hv j hj1 hj2 E ω hω hmo
  have hValid := valid_tripleCode u v w hn
  by_cases h1 : n = 1
  · subst h1
    have hd : numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) = 0 := by
      rw [numParams_eq_length u v w hbal hu hv, Subsingleton.elim w 1, CoxeterSystem.length_one]
    have hL := isLabel_one hj1 hj2 E hd
    refine iff_of_true ?_ ((mem_consistentLabels _ _ _ _).2 ⟨hL, isConsistent_one_basis hL ω⟩)
    change AnchorPencilAccepts _
    rw [AnchorPencilAccepts, pairFst_pair, pairFst_pair]
    exact ⟨hValid, .inl (rk_tripleCode u v w hn)⟩
  · exact anchorPencilTest_iff_of_eq hValid (rk_tripleCode u v w hn) u v w
      (perm_tripleCode u v w hn) rfl hn h1 hbal hu hv hj1 hj2 E ω hω hmo

/-- **Theorem 6.16.** For a strictly Monge basis `ω` of `ℚ^N` given by its rational coordinates
in binary, consistency of a label of a balanced triple `(u, v; w)` with `u ≤ w` and `v ≤ w` is
decided in polynomial time in the bit length of `w`, `L` and `ω`. -/
theorem consistencyBasisInP_anchorPencil : ConsistencyBasisInP :=
  ⟨anchorPencilTest, anchorPencilTest_mem_P, anchorPencilTest_decides⟩

/-- **Theorem 6.16 for the basis (6.18).** Consistency of a label of a balanced triple
`(u, v; w)` with `u ≤ w` and `v ≤ w` for the basis (6.18) is decided in polynomial time in the
bit length of the encoded triple and label. -/
theorem consistencyInP_anchorPencil : ConsistencyInP :=
  consistencyInP_of_basis consistencyBasisInP_anchorPencil

end Counting.AnchorPencil
