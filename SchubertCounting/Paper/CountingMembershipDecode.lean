module

public import SchubertCounting.Paper.CountingMembershipGood
public import SchubertCounting.Paper.CountingMembershipLabel

/-!
# Decoding an accepted witness (§6.4)

For an input passing the triple checks, an accepted witness `η` decodes to a consistent label
`labelOf x η` (the partition read from the anchor list and the matrix `𝓔` read from the entries)
and an integer `0 ≤ h < |det 𝓔|` (`labelOf_mem`, `hRead_lt_weight`); and `η` is the witness
string of this label and `h` (`eq_witness`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich LinearProgramming

/-- The code of the data of a label: its anchor list and the entries of `𝓔` in row order. -/
noncomputable def wcode (x : List Bool) {d : ℕ} (L : Label (rk x) d) : List Bool :=
  dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (anchorIdx L.anchor)
    (rowMajor L.exponentMatrix)

/-- The label read from a witness: the partition of the anchor list and the matrix `𝓔`. -/
noncomputable def labelOf (x : List Bool) (hv : ValidPermutationTriple (icode x))
    (η : List Bool) : Label (rk x) (dimP x hv) :=
  Label.ofData (jOf (ancRead x η)) (matOf (dimP x hv) (entRead x η))

/-- The anchor map of the label read is the partition of the anchor list. -/
theorem labelOf_anchor (x : List Bool) (hv : ValidPermutationTriple (icode x)) (η : List Bool) :
    (labelOf x hv η).anchor = jOf (ancRead x η) := rfl

/-- The label read is the label of the partition and the matrix read. -/
theorem labelOf_def (x : List Bool) (hv : ValidPermutationTriple (icode x)) (η : List Bool) :
    labelOf x hv η = Label.ofData (jOf (ancRead x η)) (matOf (dimP x hv) (entRead x η)) := rfl

/-- The nonanchor positions of a label depend only on its anchor map. -/
theorem card_nonAnchor_eq {n d : ℕ} (L : Label n d) :
    Fintype.card L.NonAnchor = Fintype.card (Label.ofAnchor (d := d) L.anchor).NonAnchor := rfl

/-- The determinant of the matrix with row-major entries, for two equal sizes. -/
theorem det_matOf_eq {d d' : ℕ} (h : d = d') (entv : ℕ → ℤ) :
    (matOf d entv).det = (Matrix.of fun a b : Fin d' => entv (a.val * d' + b.val)).det := by
  subst h
  rfl

/-- `h < |det 𝓔|` is `h² < det(𝓔)²`. -/
theorem lt_natAbs_iff (h : ℕ) (a : ℤ) : h < a.natAbs ↔ (h : ℤ) * h < a ^ 2 := by
  rw [← sq_abs a, ← Int.natCast_natAbs, sq]
  constructor
  · intro hlt
    have : (h : ℤ) < a.natAbs := by exact_mod_cast hlt
    nlinarith [Int.natCast_nonneg h]
  · intro hlt
    by_contra hle
    have : (a.natAbs : ℤ) ≤ h := by exact_mod_cast not_lt.1 hle
    nlinarith [Int.natCast_nonneg a.natAbs]

/-- The test `IndexOK` is `0 ≤ h < |det 𝓔|` for the matrix read with the verifier's size. -/
theorem indexOK_iff {x η : List Bool} {d : ℕ} (hd : d = dimW x) :
    IndexOK x η ↔ (matOf d (entRead x η)).det ≠ 0 ∧
      hRead x η < (matOf d (entRead x η)).det.natAbs := by
  rw [det_matOf_eq hd, IndexOK]
  refine and_congr_right fun hne => ?_
  rw [safeInverseDen_of_regular _ _ hne, inverseDen_eq_det_sq, lt_natAbs_iff]
  rfl

section Accepted

variable {test : Language} {x η : List Bool} (hx : TripleOK x)
  (ha : AnchorsOK x η)
include hx ha

omit hx in
/-- The anchor list read is below `N`. -/
theorem ancRead_lt {e : ℕ} (he : e < numLower (rk x)) : ancRead x η e < numLower (rk x) := by
  rw [← numPos_eq] at he ⊢
  exact (ha.1 e he).1

omit hx in
/-- The anchor list read is the anchor list of its partition. -/
theorem anchorIdx_labelOf {e : ℕ} (he : e < numPos x) :
    anchorIdx (jOf (n := rk x) (ancRead x η)) e = ancRead x η e :=
  anchorIdx_jOf (n := rk x) (anc := ancRead x η) (fun _ he' => ancRead_lt ha he')
    (by rwa [← numPos_eq])

omit hx in
/-- The partition read has `j(e) ≤ e`. -/
theorem labelOf_anchor_le (e : LowerPos (rk x)) : jOf (ancRead x η) e ≤ e :=
  (jOf_le_iff (n := rk x) (anc := ancRead x η) (fun _ he' => ancRead_lt ha he')).2
    (fun e he => (ha.1 e (by rwa [numPos_eq])).2.1) e

omit hx in
/-- The partition read has `j(j(e)) = j(e)`. -/
theorem labelOf_anchor_anchor (e : LowerPos (rk x)) :
    jOf (ancRead x η) (jOf (ancRead x η) e) = jOf (ancRead x η) e :=
  (jOf_jOf_iff (n := rk x) (anc := ancRead x η) (fun _ he' => ancRead_lt ha he')).2
    (fun e he => (ha.1 e (by rwa [numPos_eq])).2.2) e

omit ha in
/-- The entries read are the entries of the matrix read. -/
theorem rowMajor_labelOf_data {t : ℕ} (ht : t < dimW x * dimW x) :
    rowMajor (matOf (dimP x hx.valid) (entRead x η)) t = entRead x η t :=
  rowMajor_matOf (d := dimP x hx.valid) (entRead x η) (by rwa [hx.dimP_eq])

/-- The data read are the data of the partition and the matrix read. -/
theorem recode_eq_data :
    recode x η = dataBits (numPos x) (ancWidth x) (dimW x * dimW x)
      (anchorIdx (jOf (n := rk x) (ancRead x η)))
        (rowMajor (matOf (dimP x hx.valid) (entRead x η))) :=
  dataBits_congr (N := numPos x) (A := ancWidth x) (k := dimW x * dimW x)
    (anc := ancRead x η) (entv := entRead x η)
    (fun _ he => (anchorIdx_labelOf ha he).symm)
    (fun _ ht => (rowMajor_labelOf_data hx ht).symm)

/-- **The label read is consistent** when the query accepts. -/
theorem labelOf_mem (hq : pair x (recode x η) ∈ test) (hspec : DecidesConsistency test) :
    labelOf x hx.valid η ∈ labels x hx.valid := by
  rw [recode_eq_data hx ha] at hq
  rw [labelOf_def]
  exact (hx.query_iff hspec (j := jOf (ancRead x η)) (labelOf_anchor_le ha)
    (labelOf_anchor_anchor ha) (matOf (dimP x hx.valid) (entRead x η))).1 hq

omit ha in
/-- The matrix `𝓔` of the label read is the matrix read. -/
theorem exponentMatrix_labelOf (hmem : labelOf x hx.valid η ∈ labels x hx.valid) :
    (labelOf x hx.valid η).exponentMatrix = matOf (dimP x hx.valid) (entRead x η) := by
  have hc : Fintype.card (labelOf x hx.valid η).NonAnchor = dimP x hx.valid :=
    (isLabel_of_mem_labels hmem).card_nonAnchor
  rw [card_nonAnchor_eq, labelOf_anchor] at hc
  rw [labelOf_def]
  exact exponentMatrix_ofData (jOf (ancRead x η)) (matOf (dimP x hx.valid) (entRead x η)) hc

omit ha in
/-- **The integer read is below `|det 𝓔|`.** -/
theorem hRead_lt_weight (hmem : labelOf x hx.valid η ∈ labels x hx.valid)
    (hi : IndexOK x η) : hRead x η < (labelOf x hx.valid η).weight := by
  rw [Label.weight, exponentMatrix_labelOf hx hmem]
  exact ((indexOK_iff hx.dimP_eq).1 hi).2

/-- The data read are the code of the label read. -/
theorem recode_eq_wcode (hmem : labelOf x hx.valid η ∈ labels x hx.valid) :
    recode x η = wcode x (labelOf x hx.valid η) := by
  rw [wcode, exponentMatrix_labelOf hx hmem, labelOf_anchor]
  exact recode_eq_data hx ha

/-- **An accepted witness is the witness string of its label and its integer.** -/
theorem eq_witness (hmem : labelOf x hx.valid η ∈ labels x hx.valid) (hc : Canonical x η)
    (hlen : hWidth x ≤ η.length) :
    η = Nat.toBitsLE (hWidth x) (hRead x η) ++ (wcode x (labelOf x hx.valid η) ++
      List.replicate (η.length - (hWidth x + (wcode x (labelOf x hx.valid η)).length)) false) := by
  rw [← recode_eq_wcode hx ha hmem]
  exact eq_encode_of_canonical hc hlen

end Accepted

end Counting
