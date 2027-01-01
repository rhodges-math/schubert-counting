module

public import SchubertCounting.Paper.CountingWitnessCode
public import SchubertCounting.Paper.CountingInputCode
public import SchubertCounting.Paper.CountingMembershipTriple

/-!
# The verifier of Theorem 1.1 (§6.4)

The verifier `verifier test` of the proof of Theorem 1.1, on an input string `x` and a witness
string `η`, with `test` the procedure of Theorem 6.16:
* checks that `x` encodes a list of `3n` positive integers for some `n ≥ 1` whose three
  consecutive groups of `n` integers are permutations of `{1, …, n}` (`IsTripleCode`);
* checks balance by counting inversions, and `u ≤ w`, `v ≤ w` by (2.2) (`RankTest`)
  (`InputChecks`);
* checks the encoding of the witness, including the padding (`TokensOK`): `η` has the fixed
  length `p_wit(|x|)` (`witLen`), it consists of `N + ℓ(w)² + 1` codes of positive integers
  followed by zeros, the first `N` at most `N` and the next `ℓ(w)²` at most `2M + 1`;
* with `a₁, …, a_N` the first `N` integers, checks that there are `M` blocks of positions with
  equal anchor indices and that `a = min {i : a_i = a}` for each recorded anchor `a`
  (`BlocksOK`);
* checks that `𝓔` (the next `ℓ(w)²` integers minus `M + 1`, row by row) is nonsingular and that
  `1 ≤ j ≤ |det 𝓔|` for the final integer `j` (`IndexOK`);
* tests consistency by Theorem 6.16 (`labelQuery`).

Here `N` is the number of lower triangular positions, `ℓ(w)` the number of inversions of `w`
and `M = N - ℓ(w)`. The quantities of the triple are read from the encoding of [HY26]
`rankCode x`, on which the checks are `TripleChecks` and `AcceptsAt`.
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings

/-- The polynomial `p_wit(s) = 3 (s + 1)^10` of witness lengths. -/
noncomputable def witPoly : Polynomial ℕ := 3 * (Polynomial.X + 1) ^ 10

/-- The fixed witness length `p_wit(|x|)` on an input `x`. -/
def witLen (x : List Bool) : ℕ := 3 * (x.length + 1) ^ 10

/-- The witness length is the value of `p_wit` at the input length. -/
theorem witPoly_eval (x : List Bool) : witPoly.eval x.length = witLen x := by
  simp [witPoly, witLen]

/-! ### The checks on the triple -/

/-- The number of the first `p` letters of list `k` (`0, 1, 2` for `u, v, w`) whose one-based
value exceeds `q`. -/
noncomputable def aboveCount (x : List Bool) (k p q : ℕ) : ℕ :=
  ((Finset.range p).filter fun i => q ≤ ent x k i).card

/-- **The rank criterion (2.2)** for `list k ≤ w`: for all `k', j ∈ [n]`, among the first `k'`
letters, at most as many of list `k` as of `w` exceed `j`. -/
def RankTest (x : List Bool) (k : ℕ) : Prop :=
  ∀ p < rk x, ∀ q < rk x, aboveCount x k (p + 1) (q + 1) ≤ aboveCount x 2 (p + 1) (q + 1)

/-- Letters exceeding `q` and letters below `q` make up the prefix. -/
theorem aboveCount_add (x : List Bool) (k p q : ℕ) :
    aboveCount x k p q + prefixCount x k p q = p := by
  unfold aboveCount prefixCount
  have := Finset.card_filter_add_card_filter_not (s := Finset.range p) (fun i => q ≤ ent x k i)
  simp only [not_le, Finset.card_range] at this
  exact this

/-- The rank criterion (2.2) is the criterion by letters below a threshold. -/
theorem rankTest_iff (x : List Bool) (k : ℕ) : RankTest x k ↔ BruhatTest x k := by
  have ha := aboveCount_add x k
  have hw := aboveCount_add x 2
  constructor
  · intro h p hp q hq
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp [prefixCount]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [prefixCount]
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have := h p (by omega) q (by omega)
    have h1 := ha (p + 1) (q + 1)
    have h2 := hw (p + 1) (q + 1)
    omega
  · intro h p hp q hq
    have := h (p + 1) (by omega) (q + 1) (by omega)
    have h1 := ha (p + 1) (q + 1)
    have h2 := hw (p + 1) (q + 1)
    omega

/-- The checks on an encoding of [HY26]: a well-formed code of a triple, balanced, and
`u ≤ w`, `v ≤ w` by (2.2). -/
structure TripleChecks (x : List Bool) : Prop where
  /-- The input is a well-formed code of a permutation triple. -/
  valid : PaperTripleValid x
  /-- `ℓ(w) = ℓ(u) + ℓ(v)`, by counting inversions. -/
  balanced : invCount x 2 = invCount x 0 + invCount x 1
  /-- `u ≤ w` by (2.2). -/
  rank_left : RankTest x 0
  /-- `v ≤ w` by (2.2). -/
  rank_right : RankTest x 1

/-! ### Reading the witness -/

/-- The number `N + ℓ(w)²` of integers before `j`. -/
noncomputable def numTok (x : List Bool) : ℕ := numPos x + dimW x * dimW x

/-- The bound `N + 2M + 1` above which integers are not read. -/
noncomputable def cap (x : List Bool) : ℕ := numPos x + 2 * numCls x + 1

/-- The `i`th integer of the witness (zero-based), read up to `cap`. -/
noncomputable def tokVal (x η : List Bool) (i : ℕ) : ℕ := positiveValueBound (cap x) (tokenTail η i)

/-- The anchor index `a_{e+1}` recorded for the `e`th position. -/
noncomputable def ancNum (x η : List Bool) (e : ℕ) : ℕ := tokVal x η e

/-- The `t`th shifted entry of `𝓔`, row by row. -/
noncomputable def entNum (x η : List Bool) (t : ℕ) : ℕ := tokVal x η (numPos x + t)

/-- The `t`th entry of `𝓔`: the shifted entry minus `M + 1`. -/
noncomputable def entVal (x η : List Bool) (t : ℕ) : ℤ := (entNum x η t : ℤ) - (numCls x + 1 : ℕ)

/-- The code of the final integer `j`, followed by the padding. -/
noncomputable def lastTok (x η : List Bool) : List Bool := tokenTail η (numTok x)

/-- The final integer `j`. -/
noncomputable def jNum (x η : List Bool) : ℕ :=
  Nat.fromBitsLE (positiveDigits (lastTok x η)).reverse

/-- **The check of the encoding**, including the padding: the first `N + ℓ(w)²` codes are codes
of positive integers, the first `N` at most `N` and the next `ℓ(w)²` at most `2M + 1`; then
comes the code of a positive integer `j`, and then only zeros. -/
def TokensOK (x η : List Bool) : Prop :=
  (∀ i < numTok x, PositiveToken (cap x) (tokenTail η i)) ∧
    (∀ e < numPos x, ancNum x η e ≤ numPos x) ∧
    (∀ t < dimW x * dimW x, entNum x η t ≤ 2 * numCls x + 1) ∧
    0 < jNum x η ∧
    lastTok x η = positiveIntCode (jNum x η) ++ positiveRemainder (lastTok x η) ∧
    positiveRemainder (lastTok x η) =
      List.replicate (positiveRemainder (lastTok x η)).length false

/-- The number of blocks: the number of distinct anchor indices recorded. -/
noncomputable def numBlocks (x η : List Bool) : ℕ :=
  ((Finset.range (numPos x)).filter fun a => ∃ e < numPos x, ancNum x η e = a + 1).card

/-- **The check of the partition**: there are `M` blocks, and `a = min {i : a_i = a}` for each
recorded anchor `a`. -/
def BlocksOK (x η : List Bool) : Prop :=
  numBlocks x η = numCls x ∧
    ∀ e < numPos x, ancNum x η (ancNum x η e - 1) = ancNum x η e ∧
      ∀ i < ancNum x η e - 1, ancNum x η i ≠ ancNum x η e

/-- The exponent matrix `𝓔` read from the witness. -/
noncomputable def expMat (x η : List Bool) : Matrix (Fin (dimW x)) (Fin (dimW x)) ℤ :=
  matOf (dimW x) (entVal x η)

/-- **The check of the index**: `𝓔` is nonsingular and `1 ≤ j ≤ |det 𝓔|`. -/
def IndexOK (x η : List Bool) : Prop :=
  (expMat x η).det ≠ 0 ∧ 1 ≤ (jNum x η : ℤ) ∧ (jNum x η : ℤ) ≤ |(expMat x η).det|

/-- The partition and the matrix read, in the code of Theorem 6.16 (`labelCode`). -/
noncomputable def labelQuery (x η : List Bool) : List Bool :=
  dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (fun e => ancNum x η e - 1) (entVal x η)

/-- The checks of the verifier on a witness `η` of length `len`, for the triple of an encoding
`y` of [HY26], with the procedure `test` of Theorem 6.16. -/
def AcceptsAt (test : Language) (len : ℕ) (y η : List Bool) : Prop :=
  TripleChecks y ∧ η.length = len ∧ TokensOK y η ∧ BlocksOK y η ∧ IndexOK y η ∧
    pair y (labelQuery y η) ∈ test

/-! ### The verifier on the encoding of §6.4 -/

/-- **The checks of the verifier on the input** (§6.4): `x` encodes a list of `3n` positive
integers, `n ≥ 1`, whose three consecutive groups of `n` integers are permutations of
`{1, …, n}`; the triple is balanced, by counting inversions; and `u ≤ w`, `v ≤ w` by (2.2). -/
structure InputChecks (x : List Bool) : Prop where
  /-- `x` encodes a permutation triple. -/
  code : IsTripleCode x
  /-- `ℓ(w) = ℓ(u) + ℓ(v)`, by counting inversions. -/
  balanced : invCount (rankCode x) 2 = invCount (rankCode x) 0 + invCount (rankCode x) 1
  /-- `u ≤ w` by (2.2). -/
  rank_left : RankTest (rankCode x) 0
  /-- `v ≤ w` by (2.2). -/
  rank_right : RankTest (rankCode x) 1

/-- **The verifier of Theorem 1.1** (§6.4) on an input `x` and a witness `η`, with the
procedure `test` of Theorem 6.16. The quantities of the triple are read from `rankCode x`. -/
def Accepts (test : Language) (x η : List Bool) : Prop :=
  InputChecks x ∧ η.length = witLen x ∧ TokensOK (rankCode x) η ∧ BlocksOK (rankCode x) η ∧
    IndexOK (rankCode x) η ∧ pair (rankCode x) (labelQuery (rankCode x) η) ∈ test

/-- The verifier as a language of pairs `(x, η)`. -/
def verifier (test : Language) : Language := {y | Accepts test (pairFst y) (pairSnd y)}

/-- Membership in the verifier. -/
theorem pair_mem_verifier {test : Language} {x η : List Bool} :
    pair x η ∈ verifier test ↔ Accepts test x η := by
  change Accepts test (pairFst (pair x η)) (pairSnd (pair x η)) ↔ _
  rw [pairFst_pair, pairSnd_pair]

/-- The checks on the input are the checks on its encoding of [HY26]. -/
theorem inputChecks_iff {x : List Bool} : InputChecks x ↔ TripleChecks (rankCode x) :=
  ⟨fun h => ⟨paperTripleValid_rankCode_iff.2 h.code, h.balanced, h.rank_left, h.rank_right⟩,
    fun h => ⟨paperTripleValid_rankCode_iff.1 h.valid, h.balanced, h.rank_left, h.rank_right⟩⟩

/-- The verifier runs the checks on the encoding of [HY26] with the witness length
`p_wit(|x|)`. -/
theorem accepts_iff_at {test : Language} {x η : List Bool} :
    Accepts test x η ↔ AcceptsAt test (witLen x) (rankCode x) η := by
  rw [Accepts, AcceptsAt, inputChecks_iff]

/-! ### Reading a code of integers -/

/-- The integers read from a witness passing the check of the encoding. -/
noncomputable def readNums (x η : List Bool) : List ℕ :=
  (List.range (numTok x)).map (tokVal x η) ++ [jNum x η]

/-- **A string passing the check of the encoding is the code of the integers read, followed by
zeros.** -/
theorem eq_of_tokensOK {x η : List Bool} (h : TokensOK x η) :
    η = positiveListCode (readNums x η) ++
      List.replicate (positiveRemainder (lastTok x η)).length false := by
  have h1 := tokenTail_reconstruct (cap x) η (numTok x) h.1
  have h2 := h.2.2.2.2.1
  rw [h.2.2.2.2.2] at h2
  change η = positiveListCode _ ++ lastTok x η at h1
  rw [h2] at h1
  refine h1.trans ?_
  rw [readNums]
  simp only [positiveListCode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rfl

/-- The tails of a code of integers followed by zeros. -/
theorem tokenTail_listCode (l : List ℕ) (r : ℕ) {i : ℕ} (hi : i < l.length) :
    tokenTail (positiveListCode l ++ List.replicate r false) i =
      positiveIntCode l[i] ++ (positiveListCode (l.drop (i + 1)) ++ List.replicate r false) := by
  rw [tokenTail_positiveListCode l _ i hi.le, List.drop_eq_getElem_cons hi]
  simp only [positiveListCode, List.flatMap_cons, List.append_assoc]

end Counting.Witness
