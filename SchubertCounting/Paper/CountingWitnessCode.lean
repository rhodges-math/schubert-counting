module

public import SchubertCounting.Paper.CountingMembershipEncode
public import SchubertCounting.Encodings.TokenReconstruction

/-!
# The witness code of §6.4

A pair `(L, j)`, with `L = (𝓟, 𝓔)` a label (Definition 2.34) and `1 ≤ j ≤ |det 𝓔|`, is encoded
in the proof of Theorem 1.1 (§6.4) by a list of positive integers, each encoded in the same
manner as the input: an integer with `b` binary digits is `1^b 0` followed by its digits, with
no leading zero (`Encodings.positiveIntCode`). The list is
* for each of the `N` lower triangular positions in lexicographic order, the index of its anchor,
  the positions numbered from one;
* the entries of `𝓔` row by row, in the order of Definition 2.34, each plus `M + 1`;
* `j`;

and the code is padded with zeros to a fixed length.

* `labelNums`, `labelBits`, `witnessString`: the list, its code, and the padded code.
* `witnessString_inj`: since the code of each integer determines its own length, every pair has
  exactly one encoding.
* `length_labelBits_le`: the code of a pair has at most `3 (N + 1)^5` bits.
-/

@[expose] public section

namespace Counting.Witness

open Encodings

variable {n d : ℕ}

/-- The shift `M + 1` of the entries of `𝓔`, with `M = N - ℓ(w)` blocks. -/
def shift (n d : ℕ) : ℕ := numLower n - d + 1

/-- **The list of positive integers of a pair `(L, j)`** (§6.4): the anchor index of each
position, then the entries of `𝓔` row by row plus `M + 1`, then `j`. -/
noncomputable def labelNums (L : Label n d) (j : ℕ) : List ℕ :=
  (List.range (numLower n)).map (fun e => anchorIdx L.anchor e + 1) ++
    (List.range (d * d)).map (fun t => (rowMajor L.exponentMatrix t + shift n d).toNat) ++
      [j]

/-- The code of a pair `(L, j)` before padding. -/
noncomputable def labelBits (L : Label n d) (j : ℕ) : List Bool :=
  positiveListCode (labelNums L j)

/-- Padding a string with zeros to the length `len`. -/
def padTo (len : ℕ) (c : List Bool) : List Bool := c ++ List.replicate (len - c.length) false

/-- **The witness string of a pair `(L, j)`** (§6.4): its code padded with zeros to `len`. -/
noncomputable def witnessString (len : ℕ) (L : Label n d) (j : ℕ) : List Bool :=
  padTo len (labelBits L j)

/-- The number of integers of a pair is `N + ℓ(w)² + 1`. -/
theorem length_labelNums (L : Label n d) (j : ℕ) :
    (labelNums L j).length = numLower n + d * d + 1 := by
  simp only [labelNums, List.length_append, List.length_map, List.length_range,
    List.length_singleton]

/-- A code of a positive integer followed by a string determines both. -/
theorem positiveIntCode_append_inj {a b : ℕ} {s t : List Bool}
    (h : positiveIntCode a ++ s = positiveIntCode b ++ t) : a = b ∧ s = t := by
  have hd := congrArg positiveDigits h
  rw [positiveDigits_code_append, positiveDigits_code_append] at hd
  have hb : a.bits = b.bits := List.reverse_injective hd
  refine ⟨by rw [← Nat.fromBitsLE_bits a, hb, Nat.fromBitsLE_bits], ?_⟩
  have hr := congrArg positiveRemainder h
  rwa [positiveRemainder_code_append, positiveRemainder_code_append] at hr

/-- The codes of two lists of the same length, followed by strings, determine both. -/
theorem positiveListCode_append_inj {l₁ l₂ : List ℕ} {s t : List Bool}
    (hl : l₁.length = l₂.length)
    (h : positiveListCode l₁ ++ s = positiveListCode l₂ ++ t) : l₁ = l₂ ∧ s = t := by
  induction l₁ generalizing l₂ with
  | nil =>
    obtain rfl : l₂ = [] := List.eq_nil_of_length_eq_zero hl.symm
    exact ⟨rfl, h⟩
  | cons a l₁ ih =>
    obtain ⟨b, l₂, rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
    simp only [positiveListCode, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := positiveIntCode_append_inj h
    obtain ⟨rfl, rfl⟩ := ih (by simpa using hl) h'
    exact ⟨rfl, rfl⟩

/-- The anchors and the nonanchor positions make up the `N` positions. -/
theorem card_anchor_add (L : Label n d) :
    Fintype.card L.Anchor + Fintype.card L.NonAnchor = numLower n := by
  classical
  have h1 : Fintype.card L.Anchor = (Finset.univ.filter fun e => L.anchor e = e).card :=
    Fintype.card_subtype _
  have h2 : Fintype.card L.NonAnchor = (Finset.univ.filter fun e => ¬ L.anchor e = e).card :=
    Fintype.card_subtype _
  rw [h1, h2, Finset.card_filter_add_card_filter_not]
  rfl

variable {z : Equiv.Perm (Fin n)} {L : Label n d}

/-- For a label, `M = N - ℓ(w)`. -/
theorem card_allowed_eq (hL : L.IsLabel z) : Fintype.card (AllowedPos z) = numLower n - d := by
  have := card_anchor_add L
  rw [hL.card_anchor, hL.card_nonAnchor] at this
  omega

/-- For a label, `ℓ(w) ≤ N`. -/
theorem dim_le (hL : L.IsLabel z) : d ≤ numLower n := by
  have := card_anchor_add L
  rw [hL.card_nonAnchor] at this
  omega

/-- The shifted entries of a label are positive and at most `2M + 1`. -/
theorem shifted_entry (hL : L.IsLabel z) (t : ℕ) :
    0 < rowMajor L.exponentMatrix t + shift n d ∧
      rowMajor L.exponentMatrix t + shift n d ≤ ((2 * (numLower n - d) + 1 : ℕ) : ℤ) := by
  have hb := natAbs_rowMajor_le (abs_exponentMatrix_le hL) t
  rw [card_allowed_eq hL] at hb
  unfold shift
  generalize numLower n - d = M at *
  have h1 : |rowMajor L.exponentMatrix t| ≤ (M : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hb
  have h2 := abs_le.1 h1
  push_cast
  omega

/-- The integers of a label determine it, among labels. -/
theorem eq_of_labelNums_eq {L₁ L₂ : Label n d} (h₁ : L₁.IsLabel z) (h₂ : L₂.IsLabel z)
    {a b : ℕ} (h : labelNums L₁ a = labelNums L₂ b) : L₁ = L₂ ∧ a = b := by
  unfold labelNums at h
  obtain ⟨h12, hab⟩ := List.append_inj h (by simp)
  obtain ⟨hA, hB⟩ := List.append_inj h12 (by simp)
  have hj : L₁.anchor = L₂.anchor := by
    rw [← jOf_anchorIdx L₁.anchor, ← jOf_anchorIdx L₂.anchor]
    refine jOf_congr fun e he => ?_
    have := List.map_inj_left.1 hA e (List.mem_range.2 he)
    simpa using this
  have hE : L₁.exponentMatrix = L₂.exponentMatrix := by
    rw [← matOf_rowMajor L₁.exponentMatrix, ← matOf_rowMajor L₂.exponentMatrix]
    refine matOf_congr fun t ht => ?_
    have := List.map_inj_left.1 hB t (List.mem_range.2 ht)
    have e₁ := (shifted_entry h₁ t).1
    have e₂ := (shifted_entry h₂ t).1
    omega
  refine ⟨?_, by simpa using hab⟩
  rw [← ofData_eq h₁, ← ofData_eq h₂, hj, hE]

/-- **Every pair has exactly one encoding** (§6.4): two pairs of labels with the same witness
string are equal. -/
theorem witnessString_inj {L₁ L₂ : Label n d} (h₁ : L₁.IsLabel z) (h₂ : L₂.IsLabel z)
    {len a b : ℕ} (h : witnessString len L₁ a = witnessString len L₂ b) : L₁ = L₂ ∧ a = b := by
  unfold witnessString padTo labelBits at h
  have hl : (labelNums L₁ a).length = (labelNums L₂ b).length := by
    rw [length_labelNums, length_labelNums]
  exact eq_of_labelNums_eq h₁ h₂ (positiveListCode_append_inj hl h).1

/-- The length of a code of integers, each with at most `S` binary digits. -/
theorem length_listCode_le (l : List ℕ) (S : ℕ) (h : ∀ v ∈ l, v.size ≤ S) :
    (positiveListCode l).length ≤ l.length * (2 * S + 1) := by
  induction l with
  | nil => simp [positiveListCode]
  | cons v l ih =>
    have hv : v.bits.length ≤ S := (Nat.size_eq_bits_len v).symm ▸ h v (by simp)
    have hl := ih fun w hw => h w (by simp [hw])
    simp only [positiveListCode, List.flatMap_cons, List.length_append,
      length_positiveIntCode, List.length_cons] at hl ⊢
    nlinarith

/-- A natural number has at most as many binary digits as its value. -/
theorem size_le_self (m : ℕ) : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self

/-- **The code of a pair has polynomially many bits**: at most `3 (N + 1)^5`. -/
theorem length_labelBits_le (hL : L.IsLabel z) {j : ℕ} (hj : j ≤ L.weight) :
    (labelBits L j).length ≤ 3 * (numLower n + 1) ^ 5 := by
  set N := numLower n
  have hd := dim_le hL
  have hM : Fintype.card (AllowedPos z) ≤ N := by rw [card_allowed_eq hL]; omega
  have hS : ∀ v ∈ labelNums L j, v.size ≤ (N + 1) ^ 3 := by
    have hN3 : N ≤ (N + 1) ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) (N + 1)]
    intro v hv
    simp only [labelNums, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hv
    rcases hv with (⟨e, he, rfl⟩ | ⟨t, -, rfl⟩) | rfl
    · have := anchorIdx_lt L.anchor he
      exact (size_le_self _).trans (by omega)
    · have := shifted_entry hL t
      refine (size_le_self _).trans ?_
      have h3 : 2 * N + 1 ≤ (N + 1) ^ 3 := by
        have e : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
        rw [e]
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
      have h4 : (rowMajor L.exponentMatrix t + shift n d).toNat ≤ 2 * (numLower n - d) + 1 := by
        omega
      omega
    · have hw := weight_le_pow hL
      set K := d * (d * Fintype.card (AllowedPos z)).size
      have hK : K ≤ N ^ 3 := by
        have h1 : (d * Fintype.card (AllowedPos z)).size ≤ N * N :=
          (size_le_self _).trans (Nat.mul_le_mul hd hM)
        calc K ≤ N * (N * N) := Nat.mul_le_mul hd h1
          _ = N ^ 3 := by ring
      have h0 := Nat.two_pow_pos K
      have h1 : v.size ≤ K + 1 :=
        Nat.size_le.2 (by rw [pow_succ]; omega)
      have h2 : N ^ 3 + 1 ≤ (N + 1) ^ 3 := by nlinarith
      omega
  have hlen := length_listCode_le _ _ hS
  rw [length_labelNums] at hlen
  have hdd : d * d ≤ N * N := Nat.mul_le_mul hd hd
  have e1 : N + d * d + 1 ≤ (N + 1) ^ 2 := by nlinarith
  have e2 : 2 * (N + 1) ^ 3 + 1 ≤ 3 * (N + 1) ^ 3 := by
    nlinarith [Nat.one_le_pow 3 (N + 1) (by omega)]
  calc (labelBits L j).length ≤ (N + d * d + 1) * (2 * (N + 1) ^ 3 + 1) := hlen
    _ ≤ (N + 1) ^ 2 * (3 * (N + 1) ^ 3) := Nat.mul_le_mul e1 e2
    _ = 3 * (N + 1) ^ 5 := by ring

end Counting.Witness
