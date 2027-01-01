module

public import SchubertCounting.Paper.CountingWitnessCount
public import SchubertCounting.Paper.CountingWitnessFPIndex

/-!
# Theorem 1.1 for every polynomial-time procedure of Theorem 6.16

Let `test` be a polynomial-time procedure deciding consistency of labels as in Theorem 6.16.
The verifier of §6.4 built on `test` runs in deterministic polynomial time. For a balanced
triple `(u, v; w) ∈ S_n^3` with `u ≤ w` and `v ≤ w`, given by its encoding `entryCode u v w`,
its accepting witnesses are precisely the encodings of the pairs `(L, j)`, where `L = (P, 𝓔)` is
a consistent label for the basis (6.18) and `j ∈ {1, …, |det 𝓔|}`, distinct pairs having
distinct encodings; all other inputs have no accepting witness. All witnesses have the length
`p_wit(|x|) = 3(|x| + 1)^{10}`, so by Theorem 1.5 the number of accepted witnesses is
`c^w_{u,v}` and `Schubert ∈ #P`.
-/

@[expose] public section

namespace Counting.Witness

open Complexity Encodings Sandwich LinearProgramming RelativizedClasses BruhatIntervals.TypeA

variable {test : Language} {n : ℕ}

/-- The triple `(u, v; w)` is balanced, with `u ≤ w` and `v ≤ w` in Bruhat order. -/
def Admissible (u v w : Equiv.Perm (Fin n)) : Prop :=
  (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v ∧
    (permutationCoxeterSystem n).BruhatLE u w ∧ (permutationCoxeterSystem n).BruhatLE v w

/-- The consistent labels of a triple `(u, v; w)` for the basis (6.18). -/
@[irreducible] noncomputable def consLabels (u v w : Equiv.Perm (Fin n)) :
    Finset (Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) :=
  consistentLabels (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) stdWeight

/-- The consistent labels of the triple read from an encoding are the labels read by the
verifier. -/
theorem consLabels_perm (y : List Bool) (hv : ValidPermutationTriple (icode y)) :
    consLabels (perm y hv 0) (perm y hv 1) (perm y hv 2) = labels y hv := by
  unfold consLabels
  rw [labels_eq]

/-- A consistent label is a label. -/
theorem isLabel_of_mem_consLabels {u v w : Equiv.Perm (Fin n)}
    {L : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))}
    (h : L ∈ consLabels u v w) : L.IsLabel (Fin.revPerm * w) := by
  unfold consLabels at h
  exact ((mem_consistentLabels _ _ _ _).1 h).1

/-- Statements about a permutation triple transfer along equal triples. -/
theorem triple_transfer {t₀ t₁ : PermTriple} (h : t₀ = t₁) (Q : PermTriple → Prop)
    (hq : Q t₁) : Q t₀ :=
  h ▸ hq

section Triple

variable {u v w : Equiv.Perm (Fin n)}

/-- The translation of the encoding of a triple is a valid encoding of [HY26]. -/
theorem valid_entryCode (hn : 0 < n) :
    ValidPermutationTriple (icode (rankCode (entryCode u v w))) := by
  rw [rankCode_entryCode]
  exact valid_tripleCode u v w hn

/-- The triple read from the encoding of `(u, v; w)` is `(u, v; w)`. -/
theorem triple_eq_perm (hv : ValidPermutationTriple (icode (rankCode (entryCode u v w)))) :
    (⟨n, u, v, w⟩ : PermTriple) =
      ⟨_, perm _ hv 0, perm _ hv 1, perm _ hv 2⟩ :=
  entryCode_inj (eq_entryCode_perm hv)

/-- The encoding of a balanced triple with `u ≤ w` and `v ≤ w` passes the checks on the input. -/
theorem tripleChecks_entryCode (hn : 0 < n) (ha : Admissible u v w) :
    TripleChecks (rankCode (entryCode u v w)) := by
  have hv := valid_entryCode (u := u) (v := v) (w := w) hn
  exact tripleChecks_iff.2 ⟨hv, triple_transfer (triple_eq_perm hv).symm
    (fun t => Admissible t.2.1 t.2.2.1 t.2.2.2) ha⟩

/-- **The accepted witnesses of a balanced triple with `u ≤ w` and `v ≤ w`** (Theorem 1.1) are
the encodings of the pairs `(L, j)`, `L` a consistent label and `j ∈ {1, …, |det 𝓔|}`. -/
theorem verifier_iff (hspec : DecidesConsistency test) (hn : 0 < n) (ha : Admissible u v w)
    (η : List Bool) :
    pair (entryCode u v w) η ∈ verifier test ↔ ∃ L ∈ consLabels u v w,
      ∃ j ∈ Finset.Icc 1 L.weight,
        η = witnessString (witPoly.eval (entryCode u v w).length) L j := by
  have hx := tripleChecks_entryCode hn ha
  have key := pair_mem_verifier.trans (accepts_iff hspec hx η)
  rw [← consLabels_perm, ← witPoly_eval] at key
  exact triple_transfer (triple_eq_perm hx.icode_valid) (fun t =>
    pair (entryCode u v w) η ∈ verifier test ↔ ∃ L ∈ consLabels t.2.1 t.2.2.1 t.2.2.2,
      ∃ j ∈ Finset.Icc 1 L.weight,
        η = witnessString (witPoly.eval (entryCode u v w).length) L j) key

/-- The code of a pair `(L, j)` of a label of a triple of `S_n` has at most `3 (n + 1)^10`
bits. -/
theorem length_labelBits_le_pow {d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}
    (hL : L.IsLabel z) {j : ℕ} (hj : j ≤ L.weight) :
    (labelBits L j).length ≤ 3 * (n + 1) ^ 10 := by
  have h1 := length_labelBits_le hL hj
  have h2 : numLower n + 1 ≤ (n + 1) ^ 2 := by
    have e1 : numLower n = n * (n + 1) / 2 :=
      (Fintype.card_congr (Equiv.refl _)).trans (card_lowerIdx n)
    have e3 : n * (n + 1) / 2 ≤ n * (n + 1) := Nat.div_le_self _ _
    nlinarith
  calc (labelBits L j).length ≤ 3 * (numLower n + 1) ^ 5 := h1
    _ ≤ 3 * ((n + 1) ^ 2) ^ 5 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2 5)
    _ = 3 * (n + 1) ^ 10 := by rw [← pow_mul]

/-- **The witnesses have the length `p_wit(|x|)`** (§6.4). -/
theorem length_witness {L : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v)
      (Fin.revPerm * w))} (hL : L ∈ consLabels u v w) {j : ℕ} (hj : j ∈ Finset.Icc 1 L.weight) :
    (witnessString (witPoly.eval (entryCode u v w).length) L j).length =
      witPoly.eval (entryCode u v w).length := by
  have h1 := length_labelBits_le_pow (isLabel_of_mem_consLabels hL) (Finset.mem_Icc.1 hj).2
  have h2 := three_mul_le_length u v w
  have h3 : 3 * (n + 1) ^ 10 ≤ witPoly.eval (entryCode u v w).length := by
    rw [witPoly_eval, witLen]
    exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 10)
  simp only [witnessString, padTo, List.length_append, List.length_replicate]
  omega

/-- **Distinct pairs `(L, j)` have distinct encodings** (§6.4). -/
theorem witness_inj {L₁ L₂ : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v)
      (Fin.revPerm * w))} (h₁ : L₁ ∈ consLabels u v w) (h₂ : L₂ ∈ consLabels u v w) {a b : ℕ}
    (he : witnessString (witPoly.eval (entryCode u v w).length) L₁ a =
      witnessString (witPoly.eval (entryCode u v w).length) L₂ b) : L₁ = L₂ ∧ a = b :=
  witnessString_inj (isLabel_of_mem_consLabels h₁) (isLabel_of_mem_consLabels h₂) he

end Triple

/-- **For all other inputs the verifier accepts no witnesses** (Theorem 1.1): inputs that do
not encode a balanced triple `(u, v; w) ∈ S_n^3`, `n ≥ 1`, with `u ≤ w` and `v ≤ w`. -/
theorem verifier_reject {x : List Bool}
    (hx : ¬ ∃ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n ∧ x = entryCode u v w ∧
      Admissible u v w) (η : List Bool) : pair x η ∉ verifier test := by
  rw [pair_mem_verifier]
  intro ha
  obtain ⟨hv, hb, h0, h1⟩ := tripleChecks_iff.1 (inputChecks_iff.1 ha.1)
  exact hx ⟨_, _, _, _, rk_pos hv, eq_entryCode_perm hv, hb, h0, h1⟩

/-- **Theorem 1.1, for a polynomial-time procedure of Theorem 6.16.** The verifier of §6.4 is in
`P`; on the encoding of a balanced triple `(u, v; w) ∈ S_n^3` with `u ≤ w` and `v ≤ w` it
accepts exactly the encodings of the pairs `(L, j)` with `L` a consistent label for (6.18) and
`j ∈ {1, …, |det 𝓔|}`, the encoding being injective and of length `p_wit(|x|)`; it accepts
nothing on any other input; and the number of accepted witnesses of length `p_wit(|x|)` is
`Schubert(x)`. -/
theorem verifier_spec (htest : test ∈ P) (hspec : DecidesConsistency test) :
    verifier test ∈ P ∧
    (∀ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n → Admissible u v w →
      (∀ η, pair (entryCode u v w) η ∈ verifier test ↔ ∃ L ∈ consLabels u v w,
        ∃ j ∈ Finset.Icc 1 L.weight,
          η = witnessString (witPoly.eval (entryCode u v w).length) L j) ∧
      (∀ L ∈ consLabels u v w, ∀ j ∈ Finset.Icc 1 L.weight,
        (witnessString (witPoly.eval (entryCode u v w).length) L j).length =
          witPoly.eval (entryCode u v w).length) ∧
      ∀ L₁ ∈ consLabels u v w, ∀ L₂ ∈ consLabels u v w, ∀ a b : ℕ,
        witnessString (witPoly.eval (entryCode u v w).length) L₁ a =
          witnessString (witPoly.eval (entryCode u v w).length) L₂ b → L₁ = L₂ ∧ a = b) ∧
    (∀ x : List Bool, (¬ ∃ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n ∧
      x = entryCode u v w ∧ Admissible u v w) → ∀ η, pair x η ∉ verifier test) ∧
    ∀ x, schubertCat x = witnessCount (verifier test) (witPoly.eval x.length) x := by
  refine ⟨verifier_mem_P htest, fun n u v w hn ha => ?_, fun x hx => verifier_reject hx,
    schubert_eq_witnessCount hspec⟩
  refine ⟨verifier_iff hspec hn ha, fun L hL j hj => length_witness hL hj, ?_⟩
  intro L₁ h₁ L₂ h₂ a b he
  exact witness_inj h₁ h₂ he

/-- **`Schubert ∈ #P`** (Theorem 1.1), for a polynomial-time procedure of Theorem 6.16. -/
theorem schubert_mem_sharpP_of (htest : test ∈ P) (hspec : DecidesConsistency test) :
    schubertCat ∈ SharpP :=
  ⟨witPoly, verifier test, verifier_mem_P htest, schubert_eq_witnessCount hspec⟩

end Counting.Witness
