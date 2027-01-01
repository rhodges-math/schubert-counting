module

public import SchubertCounting.Paper.CountingMembershipVerifier

/-!
# Reading the canonical witnesses (§6.4)

A witness string is `h` in `H` binary digits, the code `dataBits` of the data, then zeros
(`encodeWitness`). On such a string the verifier reads back exactly `h`, the anchor list and the
entries (`widthRead_encode`, `ancRead_encode`, `entRead_encode`, `hRead_encode`), its canonical
check passes (`canonical_encode`), and conversely every string passing the canonical check is the
witness string of the data it reads (`eq_encode_of_canonical`). This is the "unique
representation of each tuple" of §6.4.
-/

@[expose] public section

namespace Counting

open Complexity Encodings LinearProgramming

/-- **The witness string** of an integer `h` and data `(anc, ent)`, followed by `r` zeros. -/
noncomputable def encodeWitness (x : List Bool) (h : ℕ) (anc : ℕ → ℕ) (entv : ℕ → ℤ) (r : ℕ) :
    List Bool :=
  Nat.toBitsLE (hWidth x) h ++
    (dataBits (numPos x) (ancWidth x) (dimW x * dimW x) anc entv ++ List.replicate r false)

/-- The code of data depends only on the anchors and entries in range. -/
theorem dataBits_congr {N A k : ℕ} {anc anc' : ℕ → ℕ} {entv entv' : ℕ → ℤ}
    (hanc : ∀ e < N, anc e = anc' e) (hent : ∀ t < k, entv t = entv' t) :
    dataBits N A k anc entv = dataBits N A k anc' entv' := by
  have hw : entryWidth k entv = entryWidth k entv' :=
    Finset.sup_congr rfl fun t ht => by rw [hent t (Finset.mem_range.1 ht)]
  have ha : (List.range N).flatMap (fun e => Nat.toBitsLE A (anc e)) =
      (List.range N).flatMap (fun e => Nat.toBitsLE A (anc' e)) :=
    List.flatMap_congr fun e he => by rw [hanc e (List.mem_range.1 he)]
  have he : (List.range k).flatMap (fun t => intField (entryWidth k entv) (entv t)) =
      (List.range k).flatMap (fun t => intField (entryWidth k entv') (entv' t)) :=
    List.flatMap_congr fun t ht => by rw [hent t (List.mem_range.1 ht), hw]
  unfold dataBits
  rw [ha, he, hw]

/-- The length of a sign-magnitude field. -/
@[simp] theorem length_intField (B : ℕ) (a : ℤ) : (intField B a).length = B + 1 := by
  simp [intField]

/-- The anchor part of the code. -/
def ancBits (N A : ℕ) (anc : ℕ → ℕ) : List Bool :=
  (List.range N).flatMap fun e => Nat.toBitsLE A (anc e)

/-- The entry part of the code. -/
def entBits (k : ℕ) (entv : ℕ → ℤ) : List Bool :=
  (List.range k).flatMap fun t => intField (entryWidth k entv) (entv t)

/-- The length of the anchor part. -/
theorem length_ancBits (N A : ℕ) (anc : ℕ → ℕ) : (ancBits N A anc).length = N * A :=
  length_flatMap_range_const N A _ fun _ => Nat.length_toBitsLE _ _

/-- The length of the entry part. -/
theorem length_entBits (k : ℕ) (entv : ℕ → ℤ) :
    (entBits k entv).length = k * (entryWidth k entv + 1) :=
  length_flatMap_range_const k _ _ fun _ => length_intField _ _

/-- The code of data, split at its three parts. -/
theorem dataBits_eq (N A k : ℕ) (anc : ℕ → ℕ) (entv : ℕ → ℤ) :
    dataBits N A k anc entv =
      (List.replicate (entryWidth k entv) true ++ [false]) ++ (ancBits N A anc ++ entBits k entv) :=
  by rw [dataBits, List.append_assoc, List.singleton_append]; rfl

/-- The length of the code of data. -/
theorem length_dataBits (N A k : ℕ) (anc : ℕ → ℕ) (entv : ℕ → ℤ) :
    (dataBits N A k anc entv).length =
      entryWidth k entv + 1 + (N * A + k * (entryWidth k entv + 1)) := by
  rw [dataBits_eq, List.length_append, List.length_append, List.length_append, length_ancBits,
    length_entBits, List.length_replicate, List.length_singleton]

/-- The leading run of ones of `1^B 0 …` is `1^B`. -/
theorem takeWhile_replicate_false (B : ℕ) (l : List Bool) :
    (List.replicate B true ++ false :: l).takeWhile id = List.replicate B true := by
  induction B with
  | zero => simp
  | succ B ih => simp [List.replicate_succ, ih]

/-- A magnitude is below `2` to its common width. -/
theorem natAbs_lt_entryWidth {k t : ℕ} (entv : ℕ → ℤ) (ht : t < k) :
    (entv t).natAbs < 2 ^ entryWidth k entv :=
  Nat.size_le.1 (Finset.le_sup (f := fun t => (entv t).natAbs.size) (Finset.mem_range.2 ht))

/-- A string `A ++ D ++ 0^r` with `|A| = H` has `D` after `H` and zeros after `D`. -/
theorem canonical_split {H : ℕ} (A D : List Bool) (r : ℕ) (hA : A.length = H) :
    ((A ++ (D ++ List.replicate r false)).drop H).take D.length = D ∧
      (A ++ (D ++ List.replicate r false)).drop (H + D.length) =
        List.replicate ((A ++ (D ++ List.replicate r false)).length - (H + D.length)) false := by
  subst hA
  refine ⟨by rw [List.drop_left, List.take_left], ?_⟩
  rw [← List.drop_drop, List.drop_left, List.drop_left]
  simp only [List.length_append, List.length_replicate]
  congr 1
  omega

section Encode

variable (x : List Bool) (h : ℕ) (anc : ℕ → ℕ) (entv : ℕ → ℤ) (r : ℕ)

/-- After `h` comes the code of the data. -/
theorem drop_hWidth_encode :
    (encodeWitness x h anc entv r).drop (hWidth x) =
      dataBits (numPos x) (ancWidth x) (dimW x * dimW x) anc entv ++ List.replicate r false :=
  List.drop_left' (Nat.length_toBitsLE _ _)

/-- **The width read is the common width of the entries.** -/
theorem widthRead_encode :
    widthRead x (encodeWitness x h anc entv r) = entryWidth (dimW x * dimW x) entv := by
  rw [widthRead, drop_hWidth_encode, dataBits, List.append_assoc, List.cons_append,
    takeWhile_replicate_false, List.length_replicate]

/-- After the width come the anchors. -/
theorem drop_dataStart_encode :
    (encodeWitness x h anc entv r).drop (dataStart x (encodeWitness x h anc entv r)) =
      ancBits (numPos x) (ancWidth x) anc ++
        (entBits (dimW x * dimW x) entv ++ List.replicate r false) := by
  rw [dataStart, widthRead_encode, encodeWitness, dataBits_eq]
  simp only [List.append_assoc]
  rw [← List.append_assoc (Nat.toBitsLE _ _), ← List.append_assoc (Nat.toBitsLE _ _ ++ _)]
  exact List.drop_left' (by simp; omega)

/-- After the anchors come the entries. -/
theorem drop_entStart_encode :
    (encodeWitness x h anc entv r).drop (entStart x (encodeWitness x h anc entv r)) =
      entBits (dimW x * dimW x) entv ++ List.replicate r false := by
  rw [entStart, ← List.drop_drop, drop_dataStart_encode]
  exact List.drop_left' (length_ancBits _ _ _)

/-- **The anchor indices read back.** -/
theorem ancRead_encode (hanc : ∀ e < numPos x, anc e < numPos x) {e : ℕ} (he : e < numPos x) :
    ancRead x (encodeWitness x h anc entv r) e = anc e := by
  have hb : blockOf (ancWidth x) (ancBits (numPos x) (ancWidth x) anc ++
      (entBits (dimW x * dimW x) entv ++ List.replicate r false)) e = Nat.toBitsLE (ancWidth x)
        (anc e) := by
    rw [blockOf_append_of_le _ _ _ _ (by rw [length_ancBits]; exact Nat.mul_le_mul_right _ he)]
    exact blockOf_flatMap (fun _ => Nat.length_toBitsLE _ _) _ _ he
  have hlt : anc e < 2 ^ ancWidth x := (hanc e he).trans (Nat.lt_size_self _)
  rw [ancRead, drop_dataStart_encode, hb, Nat.fromBitsLE_toBitsLE hlt]
  exact min_eq_left (hanc e he).le

/-- The entry fields read back. -/
theorem fieldRead_encode {t : ℕ} (ht : t < dimW x * dimW x) :
    fieldRead x (encodeWitness x h anc entv r) t =
      intField (entryWidth (dimW x * dimW x) entv) (entv t) := by
  rw [fieldRead, drop_entStart_encode, widthRead_encode,
    blockOf_append_of_le _ _ _ _ (by rw [length_entBits]; exact Nat.mul_le_mul_right _ ht)]
  exact blockOf_flatMap (fun _ => length_intField _ _) _ _ ht

/-- **The entries read back.** -/
theorem entRead_encode (hent : ∀ t < dimW x * dimW x, (entv t).natAbs ≤ numCls x) {t : ℕ}
    (ht : t < dimW x * dimW x) : entRead x (encodeWitness x h anc entv r) t = entv t := by
  have hmag : magRead x (encodeWitness x h anc entv r) t = (entv t).natAbs := by
    rw [magRead, fieldRead_encode x h anc entv r ht, intField, List.tail_cons,
      Nat.fromBitsLE_toBitsLE (natAbs_lt_entryWidth entv ht)]
    exact min_eq_left ((hent t ht).trans (Nat.le_succ _))
  have hsign : signRead x (encodeWitness x h anc entv r) t = decide (entv t < 0) := by
    rw [signRead, fieldRead_encode x h anc entv r ht, intField]
    rfl
  rw [entRead, hsign, hmag]
  by_cases hneg : entv t < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- **The magnitudes read back.** -/
theorem magRead_encode (hent : ∀ t < dimW x * dimW x, (entv t).natAbs ≤ numCls x) {t : ℕ}
    (ht : t < dimW x * dimW x) :
    magRead x (encodeWitness x h anc entv r) t = (entv t).natAbs := by
  rw [← natAbs_entRead, entRead_encode x h anc entv r hent ht]

/-- **The integer `h` reads back.** -/
theorem hRead_encode (hh : h < 2 ^ hWidth x) : hRead x (encodeWitness x h anc entv r) = h := by
  rw [hRead, encodeWitness, List.take_left' (Nat.length_toBitsLE _ _),
    Nat.fromBitsLE_toBitsLE hh]

/-- **The decoded data have the same code.** -/
theorem recode_encode (hanc : ∀ e < numPos x, anc e < numPos x)
    (hent : ∀ t < dimW x * dimW x, (entv t).natAbs ≤ numCls x) :
    recode x (encodeWitness x h anc entv r) =
      dataBits (numPos x) (ancWidth x) (dimW x * dimW x) anc entv :=
  dataBits_congr (fun _ he => ancRead_encode x h anc entv r hanc he)
    (fun _ ht => entRead_encode x h anc entv r hent ht)

/-- The length of a witness string. -/
theorem length_encode : (encodeWitness x h anc entv r).length =
    hWidth x + (dataBits (numPos x) (ancWidth x) (dimW x * dimW x) anc entv).length + r := by
  simp [encodeWitness]
  omega

/-- **Witness strings are canonical.** -/
theorem canonical_encode (hanc : ∀ e < numPos x, anc e < numPos x)
    (hent : ∀ t < dimW x * dimW x, (entv t).natAbs ≤ numCls x) :
    Canonical x (encodeWitness x h anc entv r) := by
  unfold Canonical
  rw [recode_encode x h anc entv r hanc hent]
  exact canonical_split _ _ r (Nat.length_toBitsLE _ _)

end Encode

/-- **Every canonical string is the witness string of the data it reads.** -/
theorem eq_encode_of_canonical {x η : List Bool} (hc : Canonical x η)
    (hlen : hWidth x ≤ η.length) :
    η = encodeWitness x (hRead x η) (ancRead x η) (entRead x η)
      (η.length - (hWidth x + (recode x η).length)) := by
  obtain ⟨h1, h2⟩ := hc
  have htake : Nat.toBitsLE (hWidth x) (hRead x η) = η.take (hWidth x) := by
    have := Nat.toBitsLE_fromBitsLE (η.take (hWidth x))
    rwa [List.length_take, min_eq_left hlen] at this
  rw [encodeWitness, htake]
  change η = η.take (hWidth x) ++ (recode x η ++ List.replicate _ false)
  calc η = η.take (hWidth x) ++ η.drop (hWidth x) := (List.take_append_drop _ _).symm
    _ = η.take (hWidth x) ++ ((η.drop (hWidth x)).take (recode x η).length ++
        (η.drop (hWidth x)).drop (recode x η).length) := by
      rw [List.take_append_drop (recode x η).length (η.drop (hWidth x))]
    _ = _ := by rw [h1, List.drop_drop, h2]

end Counting
