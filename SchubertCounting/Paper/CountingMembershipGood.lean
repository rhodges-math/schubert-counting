module

public import SchubertCounting.Paper.CountingMembershipTriple
public import SchubertCounting.Paper.CountingMembershipRead
public import SchubertCounting.Paper.CountingFormulaMain
public import SchubertCounting.Paper.CountingFormulaDimension

/-!
# Inputs passing the triple checks (§6.4)

An input passes the triple checks of the verifier (`TripleOK`) when it is valid, of rank other
than one, balanced, and both Bruhat tests pass. Then `(u, v; w)` is balanced with `u ≤ w` and
`v ≤ w` (`TripleOK.balanced_length`, `TripleOK.le_left`, `TripleOK.le_right`), `ℓ(w)` is the
number of parameters (`TripleOK.dimP_eq`), `m` is the number of classes
(`TripleOK.card_allowedPos`), and the query of the verifier is the test of Theorem 6.16 on the
code of the data (`TripleOK.query_iff`).
-/

@[expose] public section

namespace Counting

open Complexity Encodings Sandwich BruhatIntervals.TypeA

/-- The rank of a valid input is positive. -/
theorem rk_pos {x : List Bool} (hv : ValidPermutationTriple (icode x)) : 0 < rk x := by
  obtain ⟨rank, first, second, third, hpos, h1, h2, h3, hb, hcode, -⟩ :=
    (paperTripleValid_iff x).1 (paperTripleValid_of_valid hv)
  have hb' : ∀ value ∈ first ++ second ++ third, value ≤ rank := fun v hv' => (hb v hv').2
  have hic : icode x = encodeTriple (first.map fun value => value - 1)
      (second.map fun value => value - 1) (third.map fun value => value - 1) := by
    rw [icode, paperTripleToInternal_of_valid (paperTripleValid_of_valid hv), hcode,
      paperTripleCandidate_permutationCode rank first second third h1 h2 h3 hb']
  have hrk : rk x = rank := by
    rw [rk, inputDimension, hic, tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
    simp [listOf, h1]
  omega

/-- The number of parameters `ℓ(u') + ℓ(v')` of the triple of a valid input. -/
noncomputable abbrev dimP (x : List Bool) (hv : ValidPermutationTriple (icode x)) : ℕ :=
  numParams (Fin.revPerm * perm x hv 0) (Fin.revPerm * perm x hv 1) (Fin.revPerm * perm x hv 2)

/-- The consistent labels (Definitions 2.34 and 2.38) of the triple of a valid input. -/
@[irreducible] noncomputable def labels (x : List Bool) (hv : ValidPermutationTriple (icode x)) :
    Finset (Label (rk x) (dimP x hv)) :=
  consistentLabels (Fin.revPerm * perm x hv 0) (Fin.revPerm * perm x hv 1)
    (Fin.revPerm * perm x hv 2) stdWeight

/-- The consistent labels of the triple of a valid input, unfolded. -/
theorem labels_eq (x : List Bool) (hv : ValidPermutationTriple (icode x)) :
    labels x hv = consistentLabels (Fin.revPerm * perm x hv 0)
      (Fin.revPerm * perm x hv 1) (Fin.revPerm * perm x hv 2) stdWeight := by
  unfold labels
  rfl

/-- Membership in the consistent labels of the triple of a valid input. -/
theorem mem_labels {x : List Bool} {hv : ValidPermutationTriple (icode x)}
    {L : Label (rk x) (dimP x hv)} : L ∈ labels x hv ↔
      L ∈ consistentLabels (Fin.revPerm * perm x hv 0) (Fin.revPerm * perm x hv 1)
        (Fin.revPerm * perm x hv 2) stdWeight := by
  unfold labels
  rfl

/-- The consistent labels are the labels (Definition 2.34) that are consistent (Definition 2.38).
-/
theorem mem_labels_iff {x : List Bool} {hv : ValidPermutationTriple (icode x)}
    {L : Label (rk x) (dimP x hv)} :
    L ∈ labels x hv ↔ L.IsLabel (Fin.revPerm * perm x hv 2) ∧
      IsConsistent (Fin.revPerm * perm x hv 0) (Fin.revPerm * perm x hv 1)
        (Fin.revPerm * perm x hv 2) stdWeight L :=
  mem_labels.trans (mem_consistentLabels _ _ _ _)

/-- A consistent label satisfies Definition 2.34. -/
theorem isLabel_of_mem_labels {x : List Bool} {hv : ValidPermutationTriple (icode x)}
    {L : Label (rk x) (dimP x hv)} (h : L ∈ labels x hv) :
    L.IsLabel (Fin.revPerm * perm x hv 2) :=
  (mem_labels_iff.1 h).1

/-- The checks of the verifier on the triple: valid, rank other than one, balanced, and the
rank criterion for `u ≤ w` and `v ≤ w`. -/
structure TripleOK (x : List Bool) : Prop where
  /-- The input is well formed. -/
  valid : ValidPermutationTriple (icode x)
  /-- The rank is not one. -/
  rank_ne : rk x ≠ 1
  /-- `ℓ(w) = ℓ(u) + ℓ(v)`. -/
  balanced : invCount x 2 = invCount x 0 + invCount x 1
  /-- `u ≤ w`. -/
  bruhat_left : BruhatTest x 0
  /-- `v ≤ w`. -/
  bruhat_right : BruhatTest x 1

namespace TripleOK

variable {x : List Bool} (hx : TripleOK x)
include hx

/-- The triple is balanced. -/
theorem balanced_length :
    (permutationCoxeterSystem (rk x)).length (perm x hx.valid 2) =
      (permutationCoxeterSystem (rk x)).length (perm x hx.valid 0) +
        (permutationCoxeterSystem (rk x)).length (perm x hx.valid 1) := by
  have h0 : invCount x 0 = _ := invCount_eq_length hx.valid 0
  have h1 : invCount x 1 = _ := invCount_eq_length hx.valid 1
  have h2 : invCount x 2 = _ := invCount_eq_length hx.valid 2
  have := hx.balanced
  omega

/-- `u ≤ w`. -/
theorem le_left : (permutationCoxeterSystem (rk x)).BruhatLE (perm x hx.valid 0)
    (perm x hx.valid 2) := (bruhatTest_iff hx.valid 0).1 hx.bruhat_left

/-- `v ≤ w`. -/
theorem le_right : (permutationCoxeterSystem (rk x)).BruhatLE (perm x hx.valid 1)
    (perm x hx.valid 2) := (bruhatTest_iff hx.valid 1).1 hx.bruhat_right

/-- The number of parameters is `ℓ(w)`, the dimension read by the verifier. -/
theorem dimP_eq : dimP x hx.valid = dimW x := by
  have h2 : invCount x 2 = _ := invCount_eq_length hx.valid 2
  rw [dimP, numParams_eq_length _ _ _ hx.balanced_length hx.le_left hx.le_right, dimW, h2]

/-- The number `m` of allowed positions is the number of classes read by the verifier. -/
theorem card_allowedPos :
    Fintype.card (AllowedPos (Fin.revPerm * perm x hx.valid 2)) = numCls x := by
  have h1 := Counting.card_allowedPos (Fin.revPerm * perm x hx.valid 2)
  have h2 := length_rev_mul_add (perm x hx.valid 2)
  have h3 := numLower_eq (rk x)
  have h4 := numPos_eq x
  have h5 : invCount x 2 = _ := invCount_eq_length hx.valid 2
  rw [numCls, dimW]
  omega

/-- The code of the data of the verifier is the code of Theorem 6.16. -/
theorem labelCode_eq (j : LowerPos (rk x) → LowerPos (rk x))
    (E : Matrix (Fin (dimP x hx.valid)) (Fin (dimP x hx.valid)) ℤ) :
    labelCode j E = dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (anchorIdx j)
      (rowMajor E) := by
  unfold labelCode ancWidth
  rw [numPos_eq, ← hx.dimP_eq]

/-- **The query of the verifier is the test of Theorem 6.16.** -/
theorem query_iff {test : Language} (hspec : DecidesConsistency test)
    {j : LowerPos (rk x) → LowerPos (rk x)} (hj1 : ∀ e, j e ≤ e) (hj2 : ∀ e, j (j e) = j e)
    (E : Matrix (Fin (dimP x hx.valid)) (Fin (dimP x hx.valid)) ℤ) :
    pair x (dataBits (numPos x) (ancWidth x) (dimW x * dimW x) (anchorIdx j) (rowMajor E)) ∈
        test ↔ Label.ofData j E ∈ labels x hx.valid := by
  have h := hspec (rk x) (perm x hx.valid 0) (perm x hx.valid 1) (perm x hx.valid 2)
    (rk_pos hx.valid) hx.balanced_length hx.le_left hx.le_right j hj1 hj2 E
  rw [← eq_tripleCode hx.valid, hx.labelCode_eq] at h
  exact h.trans mem_labels.symm

end TripleOK

/-- Accepted witnesses beyond rank one are exactly those passing the triple checks and the
checks on the data. -/
theorem accepts_iff_of_ne {test : Language} {x η : List Bool} (h1 : rk x ≠ 1) :
    Accepts test x η ↔ TripleOK x ∧ AnchorsOK x η ∧
      (∀ t < dimW x * dimW x, magRead x η t ≤ numCls x) ∧ Canonical x η ∧ IndexOK x η ∧
        pair x (recode x η) ∈ test := by
  constructor
  · rintro ⟨hv, ⟨h, -⟩ | ⟨hr, hb, hu, hw, rest⟩⟩
    · exact absurd h h1
    · exact ⟨⟨hv, hr, hb, hu, hw⟩, rest⟩
  · rintro ⟨⟨hv, hr, hb, hu, hw⟩, rest⟩
    exact ⟨hv, Or.inr ⟨hr, hb, hu, hw, rest⟩⟩

end Counting
