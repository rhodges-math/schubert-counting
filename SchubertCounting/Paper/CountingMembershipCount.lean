module

public import SchubertCounting.Paper.CountingMembershipEncode
public import SchubertCounting.RelativizedClasses.WitnessCardinality

/-!
# Counting the accepted witnesses (§6.4)

"By Theorem 1.5, the number of accepted witnesses is `c^w_{u,v}`": for an input passing the
triple checks, reading the label and the integer is a bijection from the accepted witnesses of
the witness length onto the pairs `(L, h)` with `L` consistent and `0 ≤ h < |det 𝓔_L|`
(`decode_injective`, `decode_surjective`), so their number is the right side of (1.6)
(`card_accepted`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming RelativizedClasses

/-- The accepted witnesses of the witness length. -/
abbrev AcceptedWitness (test : Language) (x : List Bool) : Type :=
  {η : List Bool // η.length = witnessLength x ∧ Accepts test x η}

/-- The number of accepted witnesses is the witness count of the verifier. -/
theorem witnessCount_eq_card (test : Language) (x : List Bool) :
    witnessCount (verifier test) (witnessLength x) x = Nat.card (AcceptedWitness test x) := by
  rw [witnessCount_eq_natCard]
  have hiff : ∀ bits : Fin (witnessLength x) → Bool,
      pair x (List.ofFn bits) ∈ verifier test ↔
        (fun η => η.length = witnessLength x ∧ Accepts test x η) (List.ofFn bits) := by
    intro bits
    change Accepts test (pairFst (pair x (List.ofFn bits))) (pairSnd (pair x (List.ofFn bits))) ↔
      (List.ofFn bits).length = witnessLength x ∧ Accepts test x (List.ofFn bits)
    rw [pairFst_pair, pairSnd_pair, List.length_ofFn]
    exact (and_iff_right rfl).symm
  exact Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
    (exactWitnessListsEquiv (witnessLength x)
      (fun η => η.length = witnessLength x ∧ Accepts test x η) fun _ h => h.1))

/-- Two pairs `(a, i)` with `i < f a` are equal when their entries are. -/
theorem sigma_fin_ext {α : Type*} {f : α → ℕ} {p q : (a : α) × Fin (f a)} (h1 : p.1 = q.1)
    (h2 : (p.2 : ℕ) = q.2) : p = q := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  obtain rfl : a = b := h1
  obtain rfl : i = j := Fin.ext h2
  rfl

/-- The number of pairs `(a, i)` with `a ∈ S` and `i < f a` is `∑_{a ∈ S} f a`. -/
theorem card_sigma_fin {α : Type*} (S : Finset α) (f : α → ℕ) :
    Nat.card ((a : {a // a ∈ S}) × Fin (f a.1)) = ∑ a ∈ S, f a := by
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Finset.sum_coe_sort S f

section Good

variable {test : Language} (hspec : DecidesConsistency test) {x : List Bool} (hx : TripleOK x)

/-- The pairs `(L, h)` with `L` consistent and `0 ≤ h < |det 𝓔_L|`. -/
abbrev LabelPair : Type :=
  (L : {L : Label (rk x) (dimP x hx.valid) // L ∈ labels x hx.valid}) × Fin L.1.weight

/-- Reading the label and the integer of an accepted witness. -/
noncomputable def decode (η : AcceptedWitness test x) : LabelPair hx :=
  have hA := (accepts_iff_of_ne hx.rank_ne).1 η.2.2
  have hmem := labelOf_mem hx hA.2.1 hA.2.2.2.2.2 hspec
  ⟨⟨labelOf x hx.valid η.1, hmem⟩, ⟨hRead x η.1, hRead_lt_weight hx hmem hA.2.2.2.2.1⟩⟩

/-- The label decoded. -/
theorem decode_fst (η : AcceptedWitness test x) :
    (decode hspec hx η).1.1 = labelOf x hx.valid η.1 := rfl

/-- The integer decoded. -/
theorem decode_snd (η : AcceptedWitness test x) :
    ((decode hspec hx η).2 : ℕ) = hRead x η.1 := by
  dsimp only [decode]

/-- The decoding is injective: an accepted witness is determined by its label and integer. -/
theorem decode_injective : Function.Injective (decode hspec hx (test := test)) := by
  intro η₁ η₂ h
  have hL : labelOf x hx.valid η₁.1 = labelOf x hx.valid η₂.1 := by
    rw [← decode_fst hspec hx, ← decode_fst hspec hx, h]
  have hh : hRead x η₁.1 = hRead x η₂.1 := by
    rw [← decode_snd hspec hx, ← decode_snd hspec hx, h]
  have e : ∀ η : AcceptedWitness test x, η.1 = Nat.toBitsLE (hWidth x) (hRead x η.1) ++
      (wcode x (labelOf x hx.valid η.1) ++ List.replicate (witnessLength x -
        (hWidth x + (wcode x (labelOf x hx.valid η.1)).length)) false) := by
    intro η
    have hA := (accepts_iff_of_ne hx.rank_ne).1 η.2.2
    have hmem := labelOf_mem hx hA.2.1 hA.2.2.2.2.2 hspec
    have hlen : hWidth x ≤ η.1.length := by rw [η.2.1, witnessLength]; omega
    have := eq_witness hx hA.2.1 hmem hA.2.2.2.1 hlen
    rwa [η.2.1] at this
  apply Subtype.ext
  rw [e η₁, e η₂, hL, hh]

/-- The decoding is surjective: every pair comes from its witness string. -/
theorem decode_surjective : Function.Surjective (decode hspec hx (test := test)) := by
  rintro ⟨⟨L, hmem⟩, ⟨h, hh⟩⟩
  refine ⟨⟨witnessOf hx h (L := L), length_witnessOf hx hmem h,
    accepts_witnessOf hx hmem h hh hspec⟩, ?_⟩
  apply sigma_fin_ext
  · exact Subtype.ext ((decode_fst hspec hx _).trans (labelOf_witnessOf hx hmem h))
  · exact (decode_snd hspec hx _).trans (hRead_witnessOf hx hmem h hh)

include hspec in
/-- **The number of accepted witnesses is the right side of (1.6).** -/
theorem card_accepted :
    Nat.card (AcceptedWitness test x) =
      formulaSum (Fin.revPerm * perm x hx.valid 0) (Fin.revPerm * perm x hx.valid 1)
        (Fin.revPerm * perm x hx.valid 2) stdWeight := by
  have h1 : Nat.card (AcceptedWitness test x) = Nat.card (LabelPair hx) :=
    Nat.card_eq_of_bijective _ ⟨decode_injective hspec hx, decode_surjective hspec hx⟩
  have h2 : Nat.card (LabelPair hx) = ∑ L ∈ labels x hx.valid, L.weight :=
    card_sigma_fin (labels x hx.valid) Label.weight
  have h3 : ∑ L ∈ labels x hx.valid, L.weight = formulaSum (Fin.revPerm * perm x hx.valid 0)
      (Fin.revPerm * perm x hx.valid 1) (Fin.revPerm * perm x hx.valid 2) stdWeight := by
    rw [labels_eq, formulaSum]
  exact h1.trans (h2.trans h3)

end Good

end Counting
