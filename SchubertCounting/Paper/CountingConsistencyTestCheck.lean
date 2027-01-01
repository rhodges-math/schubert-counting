module

public import SchubertCounting.Paper.CountingMembershipEncode

/-!
# The conditions of Definition 2.38 on the code of a label

The test first checks the conditions in Definition 2.38, including nonsingularity of `𝓔`.
The test reads the code `D` of a label with the readers of the verifier of §6.4, on the
string `checkWord x D = 0^H D` (the integer `h = 0`). For the code of `(j, 𝓔)` with `j(e) ≤ e` and
`j(j(e)) = j(e)`:
* `ancRead_check`, `magRead_check`: the anchors and the magnitudes (capped at `m + 1`) read back;
* `anchorsOK_check_iff`: `AnchorsOK` is the count of the classes.
-/

@[expose] public section

namespace Counting

open Complexity Encodings LinearProgramming

/-- The string read by the label checks: `h = 0` in `H` digits, then the code of the label. -/
noncomputable def checkWord (x D : List Bool) : List Bool := List.replicate (hWidth x) false ++ D

/-- The label checks of §6.4 on a code `D`. -/
def LabelChecks (x D : List Bool) : Prop :=
  AnchorsOK x (checkWord x D) ∧
    (∀ t < dimW x * dimW x, magRead x (checkWord x D) t ≤ numCls x) ∧
    IndexOK x (checkWord x D)

variable {x : List Bool} (hx : TripleOK x) {j : LowerPos (rk x) → LowerPos (rk x)}
  (E : Matrix (Fin (dimP x hx.valid)) (Fin (dimP x hx.valid)) ℤ)

/-- The string checked is a witness string with `h = 0`. -/
theorem checkWord_eq : checkWord x (labelCode j E) =
    encodeWitness x 0 (anchorIdx j) (rowMajor E) 0 := by
  rw [checkWord, hx.labelCode_eq, encodeWitness, toBitsLE_zero, List.replicate_zero,
    List.append_nil]

/-- The anchors read back. -/
theorem ancRead_check {e : ℕ} (he : e < numPos x) :
    ancRead x (checkWord x (labelCode j E)) e = anchorIdx j e := by
  rw [checkWord_eq hx E]
  exact ancRead_encode x 0 _ _ 0 (fun e he => by
    rw [numPos_eq] at he ⊢; exact anchorIdx_lt _ he) he

/-- The magnitudes read back, capped at `m + 1`. -/
theorem magRead_check {t : ℕ} (ht : t < dimW x * dimW x) :
    magRead x (checkWord x (labelCode j E)) t = min (rowMajor E t).natAbs (numCls x + 1) := by
  rw [checkWord_eq hx E, magRead, fieldRead_encode x 0 _ _ 0 ht, intField, List.tail_cons,
    Nat.fromBitsLE_toBitsLE (natAbs_lt_entryWidth _ ht)]

/-- The entries read back, for entries bounded by `m`. -/
theorem entRead_check (hE : ∀ t < dimW x * dimW x, (rowMajor E t).natAbs ≤ numCls x) {t : ℕ}
    (ht : t < dimW x * dimW x) : entRead x (checkWord x (labelCode j E)) t = rowMajor E t := by
  rw [checkWord_eq hx E]
  exact entRead_encode x 0 _ _ 0 hE ht

/-- The integer read is `0`. -/
theorem hRead_check : hRead x (checkWord x (labelCode j E)) = 0 := by
  rw [checkWord_eq hx E]
  exact hRead_encode x 0 _ _ 0 (Nat.two_pow_pos _)

variable (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
include hj1 hj2

/-- `AnchorsOK` is the count of the classes. -/
theorem anchorsOK_check_iff :
    AnchorsOK x (checkWord x (labelCode j E)) ↔
      Fintype.card {e // j e = e} =
        Fintype.card (AllowedPos (Fin.revPerm * perm x hx.valid 2)) := by
  have hbd : ∀ e < numLower (rk x), anchorIdx j e < numLower (rk x) :=
    fun e he => anchorIdx_lt _ he
  have hjL : jOf (anchorIdx j) = j := jOf_anchorIdx j
  have hle : ∀ e < numLower (rk x), anchorIdx j e ≤ e :=
    (jOf_le_iff hbd).1 (by rw [hjL]; exact hj1)
  have hjj : ∀ e < numLower (rk x), anchorIdx j (anchorIdx j e) = anchorIdx j e :=
    (jOf_jOf_iff hbd).1 (by rw [hjL]; exact hj2)
  have hf : ((Finset.range (numPos x)).filter fun e =>
      ancRead x (checkWord x (labelCode j E)) e = e) =
      (Finset.range (numLower (rk x))).filter fun e => anchorIdx j e = e := by
    rw [← numPos_eq]
    exact Finset.filter_congr fun e he => by rw [ancRead_check hx E (Finset.mem_range.1 he)]
  have hc : Fintype.card {p : LowerPos (rk x) // jOf (anchorIdx j) p = p} =
      Fintype.card {e // j e = e} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun p => by rw [hjL])
  have h1 : ∀ e < numPos x, ancRead x (checkWord x (labelCode j E)) e < numPos x ∧
      ancRead x (checkWord x (labelCode j E)) e ≤ e ∧
      ancRead x (checkWord x (labelCode j E)) (ancRead x (checkWord x (labelCode j E)) e) =
        ancRead x (checkWord x (labelCode j E)) e := fun e he => by
    have he' : e < numLower (rk x) := by rwa [← numPos_eq]
    have hb := hbd e he'
    rw [ancRead_check hx E he, ancRead_check hx E (by rwa [numPos_eq])]
    exact ⟨by rwa [numPos_eq], hle e he', hjj e he'⟩
  rw [AnchorsOK, hf, ← card_fixed_jOf hbd, hc, hx.card_allowedPos]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

end Counting
