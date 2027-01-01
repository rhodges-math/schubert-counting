module

public import SchubertCounting.Paper.CountingConsistencyTestTriple
public import SchubertCounting.SchubertHardness.PermutationCodes

/-!
# The input code of Theorem 1.1 (§6.4)

A positive integer with `b` binary digits is encoded by `1^b 0` followed by its `b` binary
digits, with no leading zero (`Encodings.positiveIntCode`). The binary encoding of a
permutation triple `(u, v; w) ∈ S_n^3` is the concatenation of the encodings of the entries of
`u`, `v`, `w`, in that order, each in one-line notation (`entryCode`). The function `Schubert`
returns `c^w_{u,v}` on the encoding of `(u, v; w)`, `n ≥ 1`, and `0` on every string that does
not encode a permutation triple (`schubertCat`).

The encoding of [HY26] writes the code of `n` in front (`Counting.tripleCode`). It is computed
from `x` in polynomial time (`rankCode_mem_FP`): `rankCode x` is the code of a third of the
number of integer codes read from `x`, followed by `x`. It sends the encoding of `(u, v; w)` to
the encoding of [HY26] of the same triple (`rankCode_entryCode`); it is a valid encoding of
[HY26] exactly when `x` encodes a permutation triple (`paperTripleValid_rankCode_iff`); and
`Schubert(x)` is the value at `rankCode x` of `Schubert` on the encoding of [HY26]
(`schubertCat_eq`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming

variable {n : ℕ}

/-- **The binary encoding of a permutation triple** `(u, v; w) ∈ S_n^3` (§6.4): the
concatenation of the codes of the entries of `u`, `v`, `w`, in that order, each in one-line
notation. -/
def entryCode (u v w : Equiv.Perm (Fin n)) : List Bool :=
  positiveListCode (oneLine u ++ oneLine v ++ oneLine w)

/-- A string encodes a permutation triple `(u, v; w) ∈ S_n^3` for some `n ≥ 1` (§6.4). -/
def IsTripleCode (x : List Bool) : Prop :=
  ∃ n, 0 < n ∧ ∃ u v w : Equiv.Perm (Fin n), x = entryCode u v w

/-- A permutation triple `(u, v; w) ∈ S_n^3` together with `n`. -/
abbrev PermTriple : Type :=
  Σ n : ℕ, Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

open Classical in
/-- **The function `Schubert`** (§1.1, §6.4) on binary strings: on the encoding of a permutation
triple `(u, v; w) ∈ S_n^3`, `n ≥ 1`, it returns `c^w_{u,v}`; on every string that does not encode
a permutation triple it returns `0`. -/
noncomputable def schubertCat (x : List Bool) : ℕ :=
  if h : ∃ t : PermTriple, 0 < t.1 ∧ x = entryCode t.2.1 t.2.2.1 t.2.2.2 then
    SchubertIntersections.schubertCoefficient h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
  else 0

/-- The code of an integer is not empty. -/
theorem positiveIntCode_ne_nil (a : ℕ) : positiveIntCode a ≠ [] := by
  simp [positiveIntCode]

/-- The code of an integer followed by a string determines both. -/
private theorem intCode_append_inj {a b : ℕ} {s t : List Bool}
    (h : positiveIntCode a ++ s = positiveIntCode b ++ t) : a = b ∧ s = t := by
  have hd := congrArg positiveDigits h
  rw [positiveDigits_code_append, positiveDigits_code_append] at hd
  have hb : a.bits = b.bits := List.reverse_injective hd
  refine ⟨by rw [← Nat.fromBitsLE_bits a, hb, Nat.fromBitsLE_bits], ?_⟩
  have hr := congrArg positiveRemainder h
  rwa [positiveRemainder_code_append, positiveRemainder_code_append] at hr

/-- **The code of a list of integers determines the list**, since the code of each integer
determines its own length. -/
theorem positiveListCode_injective : Function.Injective positiveListCode := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ =>
      rw [positiveListCode, positiveListCode, List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.1 h.symm).1 (positiveIntCode_ne_nil b)
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      rw [positiveListCode, positiveListCode, List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.1 h).1 (positiveIntCode_ne_nil a)
    | cons b l₂ =>
      rw [positiveListCode, positiveListCode, List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨rfl, h'⟩ := intCode_append_inj h
      rw [ih h']

/-- The one-line list of a permutation of `{1, …, n}` has length `n`. -/
theorem length_oneLine (u : Equiv.Perm (Fin n)) : (oneLine u).length = n :=
  List.length_ofFn

/-- A permutation is determined by its one-line list. -/
theorem oneLine_injective : Function.Injective (oneLine (n := n)) := by
  intro u v h
  apply Equiv.ext
  intro i
  apply Fin.ext
  have := congrFun (List.ofFn_injective h) i
  omega

/-- **The encoding of a permutation triple determines the triple.** -/
theorem entryCode_inj {m : ℕ} {u v w : Equiv.Perm (Fin n)} {u' v' w' : Equiv.Perm (Fin m)}
    (h : entryCode u v w = entryCode u' v' w') :
    (⟨n, u, v, w⟩ : PermTriple) = ⟨m, u', v', w'⟩ := by
  have hl := positiveListCode_injective h
  have hnm : n = m := by
    have := congrArg List.length hl
    simp only [List.length_append, length_oneLine] at this
    omega
  subst hnm
  obtain ⟨h12, h3⟩ := List.append_inj hl (by simp only [List.length_append, length_oneLine])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by rw [length_oneLine, length_oneLine])
  rw [oneLine_injective h1, oneLine_injective h2, oneLine_injective h3]

/-- Dropping the code of `n` from the encoding of [HY26] leaves the encoding of §6.4. -/
theorem positiveRemainder_tripleCode (u v w : Equiv.Perm (Fin n)) :
    positiveRemainder (tripleCode u v w) = entryCode u v w :=
  positiveRemainder_code_append _ _

/-- The encoding of a triple has at least `3n` bits. -/
theorem three_mul_le_length (u v w : Equiv.Perm (Fin n)) :
    3 * n ≤ (entryCode u v w).length := by
  have h := length_le_positiveListCode_length (oneLine u ++ oneLine v ++ oneLine w)
  simp only [List.length_append, length_oneLine] at h
  unfold entryCode
  omega

/-- **`Schubert` at the encoding of a triple** `(u, v; w) ∈ S_n^3`, `n ≥ 1`, is `c^w_{u,v}`. -/
theorem schubertCat_entryCode (hn : 0 < n) (u v w : Equiv.Perm (Fin n)) :
    schubertCat (entryCode u v w) = SchubertIntersections.schubertCoefficient u v w := by
  have hex : ∃ t : PermTriple, 0 < t.1 ∧ entryCode u v w = entryCode t.2.1 t.2.2.1 t.2.2.2 :=
    ⟨⟨n, u, v, w⟩, hn, rfl⟩
  have key : ∀ t : PermTriple, (⟨n, u, v, w⟩ : PermTriple) = t →
      SchubertIntersections.schubertCoefficient t.2.1 t.2.2.1 t.2.2.2 =
        SchubertIntersections.schubertCoefficient u v w := by
    rintro t rfl
    rfl
  unfold schubertCat
  rw [dite_eq_left hex]
  exact key _ (entryCode_inj hex.choose_spec.2)

/-- **`Schubert` vanishes on every string that does not encode a permutation triple.** -/
theorem schubertCat_of_not {x : List Bool} (hx : ¬ IsTripleCode x) : schubertCat x = 0 := by
  unfold schubertCat
  refine dite_eq_right ?_
  rintro ⟨⟨n, u, v, w⟩, hn, rfl⟩
  exact hx ⟨n, hn, u, v, w, rfl⟩

/-! ### Reading the rank -/

/-- The number of integer codes read from a string: the number of `i < |x|` for which `i` codes
can be removed from `x` leaving a nonempty string. -/
def tokCount (x : List Bool) : ℕ :=
  ((Finset.range x.length).filter fun i => tokenTail x i ≠ []).card

/-- The rank read from a string: a third of the number of its integer codes. -/
def rankOf (x : List Bool) : ℕ := tokCount x / 3

/-- **The translation to the encoding of [HY26]**: the code of the rank read, followed by `x`. -/
def rankCode (x : List Bool) : List Bool := positiveIntCode (rankOf x) ++ x

/-- Dropping `i` codes from the code of a list leaves a nonempty string exactly when `i` is
smaller than its length. -/
theorem tokenTail_listCode_ne_nil (l : List ℕ) (i : ℕ) :
    tokenTail (positiveListCode l) i ≠ [] ↔ i < l.length := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · refine iff_of_true ?_ hi
    have h := tokenTail_positiveListCode l [] i hi.le
    rw [List.append_nil, List.append_nil, List.drop_eq_getElem_cons hi] at h
    rw [h, positiveListCode, List.flatMap_cons]
    exact fun h' => positiveIntCode_ne_nil _ (List.append_eq_nil_iff.1 h').1
  · refine iff_of_false (fun h' => h' ?_) (by omega)
    have h := tokenTail_positiveListCode l [] l.length le_rfl
    rw [List.append_nil, List.append_nil, List.drop_length] at h
    have hfix : positiveRemainder [] = [] := by simp [positiveRemainder]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + l.length := ⟨i - l.length, by omega⟩
    unfold tokenTail at h ⊢
    rw [Function.iterate_add_apply, h]
    exact Function.iterate_fixed hfix k

/-- The number of integer codes read from the code of a list is its length. -/
theorem tokCount_listCode (l : List ℕ) : tokCount (positiveListCode l) = l.length := by
  have hle := length_le_positiveListCode_length l
  have hs : ((Finset.range (positiveListCode l).length).filter fun i =>
      tokenTail (positiveListCode l) i ≠ []) = Finset.range l.length := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, tokenTail_listCode_ne_nil]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [tokCount, hs, Finset.card_range]

/-- The rank read from the encoding of a triple `(u, v; w) ∈ S_n^3` is `n`. -/
theorem rankOf_entryCode (u v w : Equiv.Perm (Fin n)) : rankOf (entryCode u v w) = n := by
  rw [rankOf, entryCode, tokCount_listCode]
  simp only [List.length_append, length_oneLine]
  omega

/-- **The translation sends the encoding of a triple to its encoding of [HY26].** -/
theorem rankCode_entryCode (u v w : Equiv.Perm (Fin n)) :
    rankCode (entryCode u v w) = tripleCode u v w := by
  rw [rankCode, rankOf_entryCode]
  rfl

/-- Dropping the code of the rank from the translation leaves `x`. -/
theorem positiveRemainder_rankCode (x : List Bool) : positiveRemainder (rankCode x) = x :=
  positiveRemainder_code_append _ _

/-- **A string whose translation is valid is the encoding of the triple read.** -/
theorem eq_entryCode_perm {x : List Bool} (hv : ValidPermutationTriple (icode (rankCode x))) :
    x = entryCode (perm (rankCode x) hv 0) (perm (rankCode x) hv 1) (perm (rankCode x) hv 2) := by
  have he := congrArg positiveRemainder (eq_tripleCode hv)
  rwa [positiveRemainder_rankCode, positiveRemainder_tripleCode] at he

/-- **The translation is a valid encoding of [HY26] exactly when `x` encodes a permutation
triple.** -/
theorem paperTripleValid_rankCode_iff {x : List Bool} :
    PaperTripleValid (rankCode x) ↔ IsTripleCode x := by
  constructor
  · intro h
    have hv : ValidPermutationTriple (icode (rankCode x)) := validPermutationTriple_translation h
    exact ⟨_, rk_pos hv, _, _, _, eq_entryCode_perm hv⟩
  · rintro ⟨n, hn, u, v, w, rfl⟩
    rw [rankCode_entryCode]
    exact paperTripleValid_of_valid (valid_tripleCode u v w hn)

/-- The rank read from a valid translation is at most the length of `x`. -/
theorem rk_rankCode_le {x : List Bool} (hv : ValidPermutationTriple (icode (rankCode x))) :
    rk (rankCode x) ≤ x.length := by
  have h := three_mul_le_length (perm (rankCode x) hv 0) (perm (rankCode x) hv 1)
    (perm (rankCode x) hv 2)
  rw [← eq_entryCode_perm hv] at h
  omega

/-- **`Schubert` is the function of [HY26] composed with the translation.** -/
theorem schubertCat_eq (x : List Bool) : schubertCat x = schubert (rankCode x) := by
  by_cases hx : IsTripleCode x
  · obtain ⟨n, hn, u, v, w, rfl⟩ := hx
    rw [schubertCat_entryCode hn, rankCode_entryCode]
    exact (schubertCoefficient_inputCode hn ![u, v, w]).symm
  · rw [schubertCat_of_not hx, schubert_of_invalid]
    exact fun h => hx (paperTripleValid_rankCode_iff.1 h)

/-! ### The translation is polynomial-time -/

/-- The number of integer codes read is polynomial-time. -/
theorem tokCount_unary : UnaryFn tokCount := by
  have hp : FPPred fun w => tokenTail (pairFst w) (pairSnd w).length ≠ [] :=
    (FPPred.eqString (tokenTail_mem_FP pairFst_mem_FP UnaryFn.index) (constFn_mem_FP [])).not
  refine ((UnaryFn.length id_mem_FP).count hp).of_eq fun z => ?_
  simp only [tokCount, pairFst_pair, pairSnd_pair, List.length_replicate, id]

/-- **The translation to the encoding of [HY26] is polynomial-time.** -/
theorem rankCode_mem_FP : rankCode ∈ FP :=
  mem_FP_of_eq (Cobham.appendFn_mem_FP
    (positiveIntCode_mem_FP (tokCount_unary.div (UnaryFn.const 3))) id_mem_FP) fun _ => rfl

/-- `x` encoding a permutation triple is a polynomial-time test. -/
theorem isTripleCode_fpPred : FPPred IsTripleCode :=
  (paperTripleValid_fpPred.comp rankCode_mem_FP).of_iff fun _ => paperTripleValid_rankCode_iff

end Counting
