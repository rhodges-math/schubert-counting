module

public import SchubertCounting.Paper.CountingWitnessEncode
public import SchubertCounting.Paper.CountingMembershipCount
public import SchubertCounting.Paper.CountingMembershipVanish

/-!
# Counting the accepted witnesses (§6.4)

* `acceptsAt_iff`: for an encoding of [HY26] of a balanced triple with `u ≤ w` and `v ≤ w` and a
  length `len ≥ 3 (n + 1)^10`, the witnesses of length `len` passing the checks are precisely the
  witness strings of the pairs `(L, j)`, `L` a consistent label and `1 ≤ j ≤ |det 𝓔|`.
* `tripleChecks_iff`: the checks on the triple hold exactly for the encodings of balanced
  triples with `u ≤ w` and `v ≤ w`; for all other inputs no witness is accepted.
* `accepts_iff`: the same for the verifier on the encoding of §6.4, of witness length
  `p_wit(|x|)`.
* `schubert_eq_witnessCount`: since every pair has exactly one encoding, each consistent label
  contributes `|det 𝓔|` accepted strings, and their total number is `c^w_{u,v}` by
  Theorem 1.5; on all other inputs both sides vanish, by grading or by Proposition 2.6.
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich RelativizedClasses BruhatIntervals.TypeA

variable {test : Language} {x : List Bool}

/-- **The witnesses passing the checks** for a balanced triple with `u ≤ w` and `v ≤ w` are
precisely the witness strings of the pairs `(L, j)`, `L` consistent and `1 ≤ j ≤ |det 𝓔|`. -/
theorem acceptsAt_iff (hspec : DecidesConsistency test) (hx : TripleChecks x) {len : ℕ}
    (hlen : 3 * (rk x + 1) ^ 10 ≤ len) (η : List Bool) :
    AcceptsAt test len x η ↔ ∃ L ∈ labels x hx.icode_valid, ∃ j ∈ Finset.Icc 1 L.weight,
      η = witnessString len L j := by
  constructor
  · intro ha
    exact ⟨readLabel hx.icode_valid η, readLabel_mem hspec hx ha, jNum x η,
      jNum_mem_Icc hspec hx ha, eq_witnessString hspec hx ha⟩
  · rintro ⟨L, hmem, j, hj, heq⟩
    rw [heq]
    exact accepts_witnessString hspec hx hlen hmem hj

/-- **The checks on the triple** hold exactly for the encodings of balanced triples with `u ≤ w`
and `v ≤ w`. -/
theorem tripleChecks_iff : TripleChecks x ↔ ∃ hv : ValidPermutationTriple (icode x),
    (permutationCoxeterSystem (rk x)).length (perm x hv 2) =
      (permutationCoxeterSystem (rk x)).length (perm x hv 0) +
        (permutationCoxeterSystem (rk x)).length (perm x hv 1) ∧
    (permutationCoxeterSystem (rk x)).BruhatLE (perm x hv 0) (perm x hv 2) ∧
    (permutationCoxeterSystem (rk x)).BruhatLE (perm x hv 1) (perm x hv 2) := by
  constructor
  · intro hx
    exact ⟨hx.icode_valid, hx.balanced_length, hx.le_left, hx.le_right⟩
  · rintro ⟨hv, hb, h0, h1⟩
    have e0 : invCount x 0 = _ := invCount_eq_length hv 0
    have e1 : invCount x 1 = _ := invCount_eq_length hv 1
    have e2 : invCount x 2 = _ := invCount_eq_length hv 2
    exact ⟨paperTripleValid_of_valid hv, by omega,
      (rankTest_iff x 0).2 ((bruhatTest_iff hv 0).2 h0),
      (rankTest_iff x 1).2 ((bruhatTest_iff hv 1).2 h1)⟩

/-- The witness length `p_wit(|x|)` is at least `3 (n + 1)^10`. -/
theorem witLen_fits (hx : TripleChecks (rankCode x)) :
    3 * (rk (rankCode x) + 1) ^ 10 ≤ witLen x := by
  have := rk_rankCode_le hx.icode_valid
  unfold witLen
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 10)

/-- **The accepted witnesses** of the verifier on the encoding of a balanced triple with
`u ≤ w` and `v ≤ w` are precisely the witness strings of length `p_wit(|x|)` of the pairs
`(L, j)`, `L` consistent and `1 ≤ j ≤ |det 𝓔|`. -/
theorem accepts_iff (hspec : DecidesConsistency test) (hx : TripleChecks (rankCode x))
    (η : List Bool) :
    Accepts test x η ↔ ∃ L ∈ labels (rankCode x) hx.icode_valid,
      ∃ j ∈ Finset.Icc 1 L.weight, η = witnessString (witLen x) L j := by
  rw [accepts_iff_at]
  exact acceptsAt_iff hspec hx (witLen_fits hx) η

/-- **For all other inputs, no witness is accepted.** -/
theorem not_accepts (h : ¬ TripleChecks (rankCode x)) (η : List Bool) : ¬ Accepts test x η :=
  fun ha => h (inputChecks_iff.1 ha.1)

/-- The number of accepted witnesses of the witness length. -/
theorem witnessCount_eq_card (test : Language) (x : List Bool) :
    witnessCount (verifier test) (witLen x) x = Nat.card {η // Accepts test x η} := by
  rw [witnessCount_eq_natCard]
  have hiff : ∀ bits : Fin (witLen x) → Bool,
      pair x (List.ofFn bits) ∈ verifier test ↔ Accepts test x (List.ofFn bits) :=
    fun _ => pair_mem_verifier
  exact Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
    (exactWitnessListsEquiv (witLen x) (Accepts test x) fun _ h => h.2.1))

section Count

variable (hspec : DecidesConsistency test) (hx : TripleChecks (rankCode x))

/-- The witness string of a pair `(L, i + 1)`, as an accepted witness. -/
noncomputable def encodePair
    (p : (L : {L // L ∈ labels (rankCode x) hx.icode_valid}) × Fin L.1.weight) :
    {η // Accepts test x η} :=
  ⟨witnessString (witLen x) p.1.1 (p.2 + 1), accepts_iff_at.2 (accepts_witnessString hspec hx
    (witLen_fits hx) p.1.2 (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, p.2.2⟩))⟩

/-- The accepted witness of a pair is its witness string. -/
theorem encodePair_val
    (p : (L : {L // L ∈ labels (rankCode x) hx.icode_valid}) × Fin L.1.weight) :
    (encodePair hspec hx p).1 = witnessString (witLen x) p.1.1 (p.2 + 1) := rfl

/-- **Each accepted witness encodes exactly one pair.** -/
theorem encodePair_bijective : Function.Bijective (encodePair hspec hx) := by
  constructor
  · intro p q he
    have hs := congrArg Subtype.val he
    rw [encodePair_val, encodePair_val] at hs
    obtain ⟨hL, ha⟩ := witnessString_inj (isLabel_of_mem_labels p.1.2)
      (isLabel_of_mem_labels q.1.2) hs
    exact sigma_fin_ext (Subtype.ext hL) (by omega)
  · intro η
    obtain ⟨L, hmem, j, hj, heq⟩ := (accepts_iff hspec hx η.1).1 η.2
    have hj' := Finset.mem_Icc.1 hj
    refine ⟨⟨⟨L, hmem⟩, ⟨j - 1, show j - 1 < L.weight by omega⟩⟩, Subtype.ext ?_⟩
    rw [encodePair_val]
    change witnessString (witLen x) L (j - 1 + 1) = η.1
    rw [Nat.sub_add_cancel hj'.1]
    exact heq.symm

include hspec in
/-- **The number of accepted witnesses is the sum of the weights of the consistent labels.** -/
theorem card_accepted :
    Nat.card {η // Accepts test x η} =
      formulaSum (Fin.revPerm * perm (rankCode x) hx.icode_valid 0)
        (Fin.revPerm * perm (rankCode x) hx.icode_valid 1)
        (Fin.revPerm * perm (rankCode x) hx.icode_valid 2) stdWeight := by
  rw [← Nat.card_eq_of_bijective _ (encodePair_bijective hspec hx),
    card_sigma_fin (labels (rankCode x) hx.icode_valid) Label.weight, labels_eq, formulaSum]

end Count

/-- **The verifier counts `Schubert`**: on every input `x`, the number of accepted witnesses of
length `p_wit(|x|)` is `c^w_{u,v}` (Theorem 1.5) when `x` encodes `(u, v; w)`, and zero on all
other inputs. -/
theorem schubert_eq_witnessCount (hspec : DecidesConsistency test) (x : List Bool) :
    schubertCat x = witnessCount (verifier test) (witPoly.eval x.length) x := by
  rw [schubertCat_eq, witPoly_eval, witnessCount_eq_card]
  by_cases hx : TripleChecks (rankCode x)
  · rw [card_accepted hspec hx, schubert_eq_perm hx.icode_valid]
    exact schubertCoefficient_eq_formulaSum_std _ _ _ hx.balanced_length hx.le_left hx.le_right
  have h0 : Nat.card {η // Accepts test x η} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun η => not_accepts hx η.1 η.2⟩)
  rw [h0]
  by_cases hv : ValidPermutationTriple (icode (rankCode x))
  swap
  · exact schubert_eq_zero hv
  rw [schubert_eq_perm hv]
  have hl : ∀ k : Fin 3, (permutationCoxeterSystem (rk (rankCode x))).length
      (perm (rankCode x) hv k) = Schubert.FinPermutation.length (perm (rankCode x) hv k) :=
    fun k => coxeterLength_eq_finLength _
  by_cases hb : (permutationCoxeterSystem (rk (rankCode x))).length (perm (rankCode x) hv 2) =
      (permutationCoxeterSystem (rk (rankCode x))).length (perm (rankCode x) hv 0) +
        (permutationCoxeterSystem (rk (rankCode x))).length (perm (rankCode x) hv 1)
  · refine schubertCoefficient_eq_zero_of_not_le _ _ _ hb fun hle => hx ?_
    exact tripleChecks_iff.2 ⟨hv, hb, hle.1, hle.2⟩
  · refine SchubertIntersections.schubertCoefficient_of_not_balanced _ _ _ ?_
    rwa [← hl 0, ← hl 1, ← hl 2]

end Counting.Witness
