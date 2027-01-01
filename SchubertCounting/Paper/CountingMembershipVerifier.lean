module

public import SchubertCounting.Paper.CountingMembershipCode
public import SchubertCounting.SchubertHardness.SchubertInput
public import SchubertCounting.Encodings.InversionCount
public import SchubertCounting.LinearProgramming.Matrix.InverseWords

/-!
# The verifier of §6.4

The verifier of the proof of the membership assertion of Theorem 1.1, on an input string `x` and
a witness string `η`:
* reject malformed inputs (`Encodings.ValidPermutationTriple` of the translated code);
* in rank one accept only the all-zero witness;
* otherwise reject an unbalanced triple (inversion counts) or a failure of either Bruhat
  comparison (the rank criterion of §2.1: for every prefix length `p` and threshold `q`, the
  prefix of `w` has at most as many letters below `q` as that of `u`, resp. `v`);
* read the integer `h` (the first `H` bits), the partition as its anchor list and the rows of `𝓔`
  (`dataBits`); check `j(e) < N`, `j(e) ≤ e`, `j(j(e)) = j(e)`, exactly `m` anchors, and the bounds
  `|α| ≤ m`;
* reject any noncanonical string: the data must be the code of the decoded data, followed by
  zeros;
* compute `det 𝓔` exactly (fraction-free elimination on the Gram matrix, which gives `det(𝓔)²`)
  and require `0 ≤ h < |det 𝓔|`, as `det 𝓔 ≠ 0` and `h² < det(𝓔)²`;
* accept precisely when the test of Theorem 6.16 accepts the input and the data.

Main definitions: `witnessLength`, `Accepts`, `verifier`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming

/-- The internal (zero-based) code of the input. -/
noncomputable def icode (x : List Bool) : List Bool := paperTripleToInternal x

/-- The rank `n` of the input. -/
noncomputable def rk (x : List Bool) : ℕ := inputDimension (icode x)

/-- Entry `i` of list `k` (`0, 1, 2` for `u, v, w`), zero-based. -/
noncomputable def ent (x : List Bool) (k i : ℕ) : ℕ := boundedTripleEntry (rk x) k i (icode x)

/-- The number of inversions of list `k`. -/
noncomputable def invCount (x : List Bool) (k : ℕ) : ℕ := naturalInversionCount (rk x) (ent x k)

/-- The number `N = n(n+1)/2` of lower positions. -/
noncomputable def numPos (x : List Bool) : ℕ := rk x * (rk x + 1) / 2

/-- The number `ℓ(w)` of parameters. -/
noncomputable def dimW (x : List Bool) : ℕ := invCount x 2

/-- The number `m = N - ℓ(w)` of classes. -/
noncomputable def numCls (x : List Bool) : ℕ := numPos x - dimW x

/-- The width `H = ℓ(w) · size(ℓ(w) m)` of the integer `h`; `|det 𝓔| ≤ (ℓ(w) m)^{ℓ(w)} < 2^H`. -/
noncomputable def hWidth (x : List Bool) : ℕ := dimW x * (dimW x * numCls x).size

/-- The width `size N` of an anchor index. -/
noncomputable def ancWidth (x : List Bool) : ℕ := (numPos x).size

/-- The witness length: `h`, then the longest data code (entries of width `size m`). -/
noncomputable def witnessLength (x : List Bool) : ℕ :=
  hWidth x + ((numCls x).size + 1) + numPos x * ancWidth x +
    dimW x * dimW x * ((numCls x).size + 1)

/-- The number of the first `p` letters of list `k` that are below `q`. -/
noncomputable def prefixCount (x : List Bool) (k p q : ℕ) : ℕ :=
  ((Finset.range p).filter fun i => ent x k i < q).card

/-- The rank criterion for `list k ≤ w`: for every prefix length and threshold, the prefix of `w`
has at most as many letters below the threshold as the prefix of list `k`. -/
def BruhatTest (x : List Bool) (k : ℕ) : Prop :=
  ∀ p < rk x + 1, ∀ q < rk x + 1, prefixCount x 2 p q ≤ prefixCount x k p q

/-- The width `B` read in unary after `h`. -/
noncomputable def widthRead (x η : List Bool) : ℕ := ((η.drop (hWidth x)).takeWhile id).length

/-- The start of the anchor list. -/
noncomputable def dataStart (x η : List Bool) : ℕ := hWidth x + widthRead x η + 1

/-- The anchor index read for position `e` (capped at `N`). -/
noncomputable def ancRead (x η : List Bool) (e : ℕ) : ℕ :=
  min (Nat.fromBitsLE (blockOf (ancWidth x) (η.drop (dataStart x η)) e)) (numPos x)

/-- The start of the entries. -/
noncomputable def entStart (x η : List Bool) : ℕ := dataStart x η + numPos x * ancWidth x

/-- The field of the entry with row-major index `t`. -/
noncomputable def fieldRead (x η : List Bool) (t : ℕ) : List Bool :=
  blockOf (widthRead x η + 1) (η.drop (entStart x η)) t

/-- The sign bit of an entry. -/
noncomputable def signRead (x η : List Bool) (t : ℕ) : Bool := (fieldRead x η t).headD false

/-- The magnitude of an entry (capped at `m + 1`). -/
noncomputable def magRead (x η : List Bool) (t : ℕ) : ℕ :=
  min (Nat.fromBitsLE (fieldRead x η t).tail) (numCls x + 1)

/-- The entry with row-major index `t`. -/
noncomputable def entRead (x η : List Bool) (t : ℕ) : ℤ :=
  if signRead x η t then -(magRead x η t : ℤ) else magRead x η t

/-- The absolute value of a decoded entry is its magnitude. -/
theorem natAbs_entRead (x η : List Bool) (t : ℕ) : (entRead x η t).natAbs = magRead x η t := by
  unfold entRead
  split <;> simp

/-- A decoded entry is negative exactly when its sign bit is set and its magnitude is positive. -/
theorem entRead_neg_iff (x η : List Bool) (t : ℕ) :
    entRead x η t < 0 ↔ signRead x η t = true ∧ 0 < magRead x η t := by
  unfold entRead
  split <;> simp_all

/-- The decoded matrix `𝓔`. -/
noncomputable def entMat (x η : List Bool) (k i : ℕ) : ℤ := entRead x η (k * dimW x + i)

/-- The integer `h`. -/
noncomputable def hRead (x η : List Bool) : ℕ := Nat.fromBitsLE (η.take (hWidth x))

/-- The code of the decoded data. -/
noncomputable def recode (x η : List Bool) : List Bool :=
  dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (ancRead x η) (entRead x η)

/-- The checks on the anchor list: `j(e) < N`, `j(e) ≤ e`, `j(j(e)) = j(e)`, and `m` anchors. -/
def AnchorsOK (x η : List Bool) : Prop :=
  (∀ e < numPos x, ancRead x η e < numPos x ∧ ancRead x η e ≤ e ∧
    ancRead x η (ancRead x η e) = ancRead x η e) ∧
  ((Finset.range (numPos x)).filter fun e => ancRead x η e = e).card = numCls x

/-- The canonical form: the data are the code of the decoded data, followed by zeros. -/
def Canonical (x η : List Bool) : Prop :=
  (η.drop (hWidth x)).take (recode x η).length = recode x η ∧
    η.drop (hWidth x + (recode x η).length) =
      List.replicate (η.length - (hWidth x + (recode x η).length)) false

/-- `0 ≤ h < |det 𝓔|`, tested as `det 𝓔 ≠ 0` and `h² < det(𝓔)²`. -/
def IndexOK (x η : List Bool) : Prop :=
  (Matrix.of fun a b : Fin (dimW x) => entMat x η a b).det ≠ 0 ∧
    (hRead x η : ℤ) * hRead x η < safeInverseDen (entMat x η) (dimW x)

/-- **The verifier of §6.4** on an input `x` and a witness `η`, with the test `test` of
Theorem 6.16. -/
def Accepts (test : Language) (x η : List Bool) : Prop :=
  ValidPermutationTriple (icode x) ∧
    ((rk x = 1 ∧ η = List.replicate η.length false) ∨
      (rk x ≠ 1 ∧ invCount x 2 = invCount x 0 + invCount x 1 ∧ BruhatTest x 0 ∧
        BruhatTest x 1 ∧ AnchorsOK x η ∧ (∀ t < dimW x * dimW x, magRead x η t ≤ numCls x) ∧
        Canonical x η ∧ IndexOK x η ∧ pair x (recode x η) ∈ test))

/-- The verifier as a language of pairs. -/
def verifier (test : Language) : Language := {y | Accepts test (pairFst y) (pairSnd y)}

end Counting
