module

public import SchubertCounting.Paper.CountingMembershipDecode
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Encoding a consistent label (§6.4)

For an input passing the triple checks, every consistent label `L` and every integer
`0 ≤ h < |det 𝓔|` give an accepted witness of the exact witness length (`witnessOf`,
`length_witnessOf`, `accepts_witnessOf`) which decodes back to `L` and `h` (`labelOf_witnessOf`,
`hRead_witnessOf`). The bound `|det 𝓔| ≤ ℓ(w)! m^{ℓ(w)} ≤ 2^H` (`weight_le_pow`) is the bound
`|det 𝓔| ≤ ℓ(w)! m^{ℓ(w)}` of §6.4.
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming

/-- Row-major entries of a matrix with entries in `[-m, m]` lie in `[-m, m]`. -/
theorem natAbs_rowMajor_le {d m : ℕ} {E : Matrix (Fin d) (Fin d) ℤ}
    (hE : ∀ k i, |E k i| ≤ m) (t : ℕ) : (rowMajor E t).natAbs ≤ m := by
  unfold rowMajor
  split
  · rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact hE _ _
  · simp

/-- The entries of the matrix `𝓔` of a label lie in `[-m, m]`. -/
theorem abs_exponentMatrix_le {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d}
    (hL : L.IsLabel z) (k i : Fin d) :
    |L.exponentMatrix k i| ≤ (Fintype.card (AllowedPos z) : ℤ) := by
  rw [Label.exponentMatrix_apply hL]
  exact hL.row_bound _ _

/-- **The bound on `|det 𝓔|`** (§6.4): `|det 𝓔| ≤ ℓ(w)! m^{ℓ(w)} ≤ 2^{ℓ(w) ⌈log(ℓ(w) m)⌉}`. -/
theorem weight_le_pow {n d : ℕ} {z : Equiv.Perm (Fin n)} {L : Label n d} (hL : L.IsLabel z) :
    L.weight ≤ 2 ^ (d * (d * Fintype.card (AllowedPos z)).size) := by
  set m := Fintype.card (AllowedPos z)
  have h1 : |L.exponentMatrix.det| ≤ ((d.factorial * m ^ d : ℕ) : ℤ) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := L.exponentMatrix)
      (x := (m : ℤ)) fun k i => abs_exponentMatrix_le hL k i
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  have h2 : L.weight ≤ d.factorial * m ^ d := by
    rw [Label.weight, ← Int.ofNat_le, Int.natCast_natAbs]
    exact h1
  have h3 : d.factorial * m ^ d ≤ (d * m) ^ d := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ d.factorial_le_pow
  have h4 : (d * m) ^ d ≤ (2 ^ (d * m).size) ^ d :=
    Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  rw [← pow_mul, mul_comm ((d * m).size)] at h4
  exact h2.trans (h3.trans h4)

/-- The common width of the entries of a code is at most the width of `m`. -/
theorem entryWidth_le {k m : ℕ} {entv : ℕ → ℤ} (h : ∀ t < k, (entv t).natAbs ≤ m) :
    entryWidth k entv ≤ m.size :=
  Finset.sup_le fun t ht => Nat.size_le_size (h t (Finset.mem_range.1 ht))

section Encode

variable {test : Language} {x : List Bool} (hx : TripleOK x) {L : Label (rk x) (dimP x hx.valid)}
  (hmem : L ∈ labels x hx.valid) (h : ℕ)

/-- **The witness string of a label and an integer**, zero padded to the witness length. -/
noncomputable def witnessOf : List Bool :=
  encodeWitness x h (anchorIdx L.anchor) (rowMajor L.exponentMatrix)
    (witnessLength x - (hWidth x + (wcode x L).length))

/-- The witness string is the witness string of the code of the label. -/
theorem witnessOf_eq : witnessOf hx h (L := L) = encodeWitness x h (anchorIdx L.anchor)
    (rowMajor L.exponentMatrix) (witnessLength x - (hWidth x + (wcode x L).length)) := rfl

include hmem

omit h in
/-- A consistent label satisfies Definition 2.34. -/
theorem isLabel_of_mem : L.IsLabel (Fin.revPerm * perm x hx.valid 2) :=
  isLabel_of_mem_labels hmem

omit hmem h in
/-- The anchor list of a consistent label is below `N`. -/
theorem anchorIdx_lt' {e : ℕ} (he : e < numPos x) : anchorIdx L.anchor e < numPos x := by
  rw [numPos_eq] at he ⊢
  exact anchorIdx_lt _ he

omit h in
/-- The entries of a consistent label are at most `m` in absolute value. -/
theorem natAbs_entries_le (t : ℕ) : (rowMajor L.exponentMatrix t).natAbs ≤ numCls x := by
  rw [← hx.card_allowedPos]
  exact natAbs_rowMajor_le (abs_exponentMatrix_le (isLabel_of_mem hx hmem)) t

omit h in
/-- The code of a consistent label fits the witness length after `h`. -/
theorem wcode_length_le : hWidth x + (wcode x L).length ≤ witnessLength x := by
  have hB := entryWidth_le (k := dimW x * dimW x) fun t _ => natAbs_entries_le hx hmem t
  have hk := Nat.mul_le_mul_left (dimW x * dimW x) (Nat.add_le_add_right hB 1)
  rw [wcode, length_dataBits, witnessLength]
  omega

/-- **The witness string has the witness length.** -/
theorem length_witnessOf : (witnessOf hx h (L := L)).length = witnessLength x := by
  have h1 := length_encode x h (anchorIdx L.anchor) (rowMajor L.exponentMatrix)
    (witnessLength x - (hWidth x + (wcode x L).length))
  have hw : dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (anchorIdx L.anchor)
      (rowMajor L.exponentMatrix) = wcode x L := rfl
  rw [hw] at h1
  have h2 := wcode_length_le hx hmem
  rw [witnessOf_eq, h1]
  omega

variable (hh : h < L.weight)
include hh

/-- `h` fits its `H` binary digits. -/
theorem lt_pow_hWidth : h < 2 ^ hWidth x := by
  have hw := weight_le_pow (isLabel_of_mem hx hmem)
  have e1 : dimP x hx.valid * (dimP x hx.valid *
      Fintype.card (AllowedPos (Fin.revPerm * perm x hx.valid 2))).size = hWidth x := by
    rw [hWidth, hx.card_allowedPos, hx.dimP_eq]
  exact hh.trans_le (hw.trans_eq (congrArg (2 ^ ·) e1))

/-- **The integer `h` reads back.** -/
theorem hRead_witnessOf : hRead x (witnessOf hx h (L := L)) = h :=
  hRead_encode _ _ _ _ _ (lt_pow_hWidth hx hmem h hh)

omit hmem hh in
/-- The anchor list reads back. -/
theorem ancRead_witnessOf {e : ℕ} (he : e < numPos x) :
    ancRead x (witnessOf hx h (L := L)) e = anchorIdx L.anchor e :=
  ancRead_encode _ _ _ _ _ (fun _ he' => anchorIdx_lt' hx he') he

omit hh in
/-- The entries read back. -/
theorem entRead_witnessOf {t : ℕ} (ht : t < dimW x * dimW x) :
    entRead x (witnessOf hx h (L := L)) t = rowMajor L.exponentMatrix t :=
  entRead_encode _ _ _ _ _ (fun t _ => natAbs_entries_le hx hmem t) ht

omit hh in
/-- The matrix read is `𝓔`. -/
theorem matOf_witnessOf :
    matOf (dimP x hx.valid) (entRead x (witnessOf hx h (L := L))) = L.exponentMatrix := by
  rw [← matOf_rowMajor L.exponentMatrix]
  exact matOf_congr fun t ht => entRead_witnessOf hx hmem h (by rwa [← hx.dimP_eq])

omit hh in
/-- **The label reads back.** -/
theorem labelOf_witnessOf : labelOf x hx.valid (witnessOf hx h (L := L)) = L := by
  have hj : jOf (ancRead x (witnessOf hx h (L := L))) = L.anchor := by
    rw [← jOf_anchorIdx L.anchor]
    exact jOf_congr fun e he => ancRead_witnessOf hx h (by rwa [numPos_eq])
  rw [labelOf, hj, matOf_witnessOf hx hmem h]
  exact ofData_eq (isLabel_of_mem hx hmem)

omit hh in
/-- **The witness string passes the anchor checks.** -/
theorem anchorsOK_witnessOf : AnchorsOK x (witnessOf hx h (L := L)) := by
  have hL := isLabel_of_mem hx hmem
  have hbd : ∀ e < numLower (rk x), anchorIdx L.anchor e < numLower (rk x) :=
    fun e he => anchorIdx_lt _ he
  have hjL : jOf (anchorIdx L.anchor) = L.anchor := jOf_anchorIdx L.anchor
  have hle : ∀ e < numLower (rk x), anchorIdx L.anchor e ≤ e :=
    (jOf_le_iff hbd).1 (by rw [hjL]; exact hL.anchor_le)
  have hjj : ∀ e < numLower (rk x), anchorIdx L.anchor (anchorIdx L.anchor e) =
      anchorIdx L.anchor e := (jOf_jOf_iff hbd).1 (by rw [hjL]; exact hL.anchor_anchor)
  refine ⟨fun e he => ?_, ?_⟩
  · have he' : e < numLower (rk x) := by rwa [← numPos_eq]
    rw [ancRead_witnessOf hx h he,
      ancRead_witnessOf hx h (anchorIdx_lt' hx he)]
    exact ⟨anchorIdx_lt' hx he, hle e he', hjj e he'⟩
  · have hf : ((Finset.range (numPos x)).filter fun e =>
        ancRead x (witnessOf hx h (L := L)) e = e) =
        (Finset.range (numLower (rk x))).filter fun e => anchorIdx L.anchor e = e := by
      rw [← numPos_eq]
      exact Finset.filter_congr fun e he => by
        rw [ancRead_witnessOf hx h (Finset.mem_range.1 he)]
    have hc : Fintype.card {p : LowerPos (rk x) // jOf (anchorIdx L.anchor) p = p} =
        Fintype.card L.Anchor :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun p => by rw [hjL])
    rw [hf, ← card_fixed_jOf hbd, hc, hL.card_anchor, hx.card_allowedPos]

/-- **The witness string is accepted.** -/
theorem accepts_witnessOf (hspec : DecidesConsistency test) :
    Accepts test x (witnessOf hx h (L := L)) := by
  have hL := isLabel_of_mem hx hmem
  have hanc : ∀ e < numPos x, anchorIdx L.anchor e < numPos x :=
    fun e he => anchorIdx_lt' hx he
  have hent : ∀ t < dimW x * dimW x, (rowMajor L.exponentMatrix t).natAbs ≤ numCls x :=
    fun t _ => natAbs_entries_le hx hmem t
  have hr : recode x (witnessOf hx h (L := L)) = wcode x L :=
    recode_encode x h (anchorIdx L.anchor) (rowMajor L.exponentMatrix) _ hanc hent
  refine (accepts_iff_of_ne hx.rank_ne).2 ⟨hx, anchorsOK_witnessOf hx hmem h,
    fun t ht => ?_, ?_, ?_, ?_⟩
  · have := magRead_encode x h (anchorIdx L.anchor) (rowMajor L.exponentMatrix)
      (witnessLength x - (hWidth x + (wcode x L).length)) hent ht
    rw [witnessOf_eq, this]
    exact hent t ht
  · rw [witnessOf_eq]
    exact canonical_encode x h _ _ _ hanc hent
  · rw [indexOK_iff hx.dimP_eq, matOf_witnessOf hx hmem h, hRead_witnessOf hx hmem h hh]
    exact ⟨hL.det_ne, hh⟩
  · rw [hr, wcode]
    refine (hx.query_iff hspec (j := L.anchor) hL.anchor_le hL.anchor_anchor
      L.exponentMatrix).2 ?_
    rw [ofData_eq hL]
    exact hmem

end Encode

end Counting
