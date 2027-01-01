module

public import SchubertCounting.Paper.CountingConsistencyTestFPSel
public import SchubertCounting.Paper.CountingConsistencyTestTriple
public import SchubertCounting.Paper.CountingConsistencyTestRankOne
public import SchubertCounting.RelativizedClasses.DecisionBridge

/-!
# Theorem 6.16 from a test at one prime

The test (`consistencyTest g`, for a test `g` at one prime): read the triple; in rank one accept;
otherwise check the conditions of Definition 2.38 as in §6.4 (`LabelChecks`) and apply the
acceptance rule over several primes (`SelRule`) to the outputs of `g` at the consecutive primes
below `primeCutoff N`.
* `consistencyTest_mem_P`: the test is in `P` when `g ∈ FP`;
* `consistencyTest_iff`: it accepts exactly the consistent labels when `g` satisfies
  the specification of a test at one prime (`PrimeTestSpec`);
* `decidesConsistency_of_spec`: **the test decides consistency**, given a correct test at one
  prime.
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich BruhatIntervals.TypeA LinearProgramming

/-- Acceptance by the test of Theorem 6.16 with the test `g` at one prime. -/
def ConsistencyAccepts (g : List Bool → List Bool) (y : List Bool) : Prop :=
  ValidPermutationTriple (icode (pairFst y)) ∧
    (rk (pairFst y) = 1 ∨
      (LabelChecks (pairFst y) (pairSnd y) ∧ SelRule g y (numPos (pairFst y))))

/-- **The test of Theorem 6.16.** -/
def consistencyTest (g : List Bool → List Bool) : Language := {y | ConsistencyAccepts g y}

/-- **The test runs in polynomial time.** -/
theorem consistencyTest_mem_P {g : List Bool → List Bool} (hg : g ∈ FP) :
    consistencyTest g ∈ P := by
  have hc : (fun y => checkWord (pairFst y) (pairSnd y)) ∈ FP :=
    Cobham.appendFn_mem_FP ((hWidth_unary pairFst_mem_FP).replicate_mem_FP false) pairSnd_mem_FP
  refine RelativizedClasses.mem_P_of_fpPred ?_
  exact (validPermutationTriple_fpPred.comp (icode_comp pairFst_mem_FP)).and
    ((FPPred.eq (rk_unary pairFst_mem_FP) (UnaryFn.const 1)).or
      (((anchorsOK_fpPred pairFst_mem_FP hc).and ((magBound_fpPred pairFst_mem_FP hc).and
        (indexOK_fpPred pairFst_mem_FP hc))).and
        (selRule_fpPred hg (numPos_unary pairFst_mem_FP))))

variable {g : List Bool → List Bool}

/-- **The test decides consistency** on the inputs of a valid triple of rank at least two. -/
theorem consistencyTest_iff (hspec : PrimeTestSpec g) {x : List Bool} (hx : TripleOK x)
    {j : LowerPos (rk x) → LowerPos (rk x)} (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
    (E : Matrix (Fin (dimP x hx.valid)) (Fin (dimP x hx.valid)) ℤ) :
    pair x (labelCode j E) ∈ consistencyTest g ↔ Label.ofData j E ∈ labels x hx.valid := by
  have hn2 : 2 ≤ rk x := by have := rk_pos hx.valid; have := hx.rank_ne; omega
  have hfacts : ∀ hL : (Label.ofData j E).IsLabel (Fin.revPerm * perm x hx.valid 2),
      PrimeFacts (a := Fin.revPerm * perm x hx.valid 0) (a' := Fin.revPerm * perm x hx.valid 1)
        (z := Fin.revPerm * perm x hx.valid 2) (L := Label.ofData j E) hL g
        (pair x (labelCode j E)) := fun hL p hp => by
    have h := hspec (rk x) (perm x hx.valid 0) (perm x hx.valid 1) (perm x hx.valid 2) hn2
      hx.balanced_length hx.le_left hx.le_right j E hL p hp
    revert h
    generalize hc : tripleCode (perm x hx.valid 0) (perm x hx.valid 1) (perm x hx.valid 2) = c
    have hxc : x = c := (eq_tripleCode hx.valid).trans hc
    subst hxc
    exact id
  have hpos : 0 < rk x := by omega
  change ConsistencyAccepts g _ ↔ _
  rw [ConsistencyAccepts, pairFst_pair, pairSnd_pair, mem_labels, mem_consistentLabels,
    numPos_eq]
  constructor
  · rintro ⟨-, h1 | ⟨hc, hsel⟩⟩
    · exact absurd h1 hx.rank_ne
    · have hL := (labelChecks_iff hx E hj1 hj2).1 hc
      exact ⟨hL, (selRule_iff hpos (hfacts hL)).1 hsel⟩
  · rintro ⟨hL, hcons⟩
    exact ⟨hx.valid, Or.inr ⟨(labelChecks_iff hx E hj1 hj2).2 hL,
      (selRule_iff hpos (hfacts hL)).2 hcons⟩⟩

/-- Transport from an input read by the verifier to the triple it encodes. -/
theorem consistencyTest_iff_of_eq (hspec : PrimeTestSpec g) {x : List Bool}
    (hv : ValidPermutationTriple (icode x)) {m : ℕ} (hm : rk x = m) (u v w : Equiv.Perm (Fin m))
    (hperm : ∀ k i, (perm x hv k i).val = (![u, v, w] k (Fin.cast hm i)).val)
    (hx0 : x = tripleCode u v w) (h1 : m ≠ 1)
    (hbal : (permutationCoxeterSystem m).length w =
      (permutationCoxeterSystem m).length u + (permutationCoxeterSystem m).length v)
    (hu : (permutationCoxeterSystem m).BruhatLE u w)
    (hw : (permutationCoxeterSystem m).BruhatLE v w)
    {j : LowerPos m → LowerPos m} (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
    (E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ) :
    pair (tripleCode u v w) (labelCode j E) ∈ consistencyTest g ↔
      Label.ofData j E ∈ consistentLabels (Fin.revPerm * u) (Fin.revPerm * v)
        (Fin.revPerm * w) stdWeight := by
  subst hm
  have e0 : perm x hv 0 = u := Equiv.ext fun i => Fin.ext (by simpa using hperm 0 i)
  have e1 : perm x hv 1 = v := Equiv.ext fun i => Fin.ext (by simpa using hperm 1 i)
  have e2 : perm x hv 2 = w := Equiv.ext fun i => Fin.ext (by simpa using hperm 2 i)
  subst e0 e1 e2
  have hb : invCount x 2 = invCount x 0 + invCount x 1 := by
    have h0 : invCount x 0 = _ := invCount_eq_length hv 0
    have h1 : invCount x 1 = _ := invCount_eq_length hv 1
    have h2 : invCount x 2 = _ := invCount_eq_length hv 2
    omega
  have hx : TripleOK x := ⟨hv, h1, hb, (bruhatTest_iff hv 0).2 hu, (bruhatTest_iff hv 1).2 hw⟩
  rw [← hx0, ← mem_labels]
  exact consistencyTest_iff hspec hx hj1 hj2 E

/-- **The test decides consistency** (`DecidesConsistency`), given a correct test at one prime. -/
theorem decidesConsistency_of_spec (hspec : PrimeTestSpec g) :
    DecidesConsistency (consistencyTest g) := by
  intro n u v w hn hbal hu hw j hj1 hj2 E
  have hval := valid_tripleCode u v w hn
  by_cases h1 : n = 1
  · subst h1
    have hd : numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) = 0 := by
      rw [numParams_eq_length u v w hbal hu hw, Subsingleton.elim w 1, CoxeterSystem.length_one]
    have hL := isLabel_one hj1 hj2 E hd
    refine iff_of_true ?_ ((mem_consistentLabels _ _ _ _).2 ⟨hL, isConsistent_one hL⟩)
    change ConsistencyAccepts g _
    rw [ConsistencyAccepts, pairFst_pair]
    exact ⟨hval, Or.inl (rk_tripleCode u v w hn)⟩
  · exact consistencyTest_iff_of_eq hspec hval (rk_tripleCode u v w hn) u v w
      (perm_tripleCode u v w hn) rfl h1 hbal hu hw hj1 hj2 E

end Counting
