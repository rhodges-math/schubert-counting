module

public import SchubertCounting.Paper.CountingFormulaMain
public import SchubertCounting.Encodings.PermutationCode
public import SchubertCounting.RelativizedClasses.WitnessCounts

/-!
# The codes of §6.4 and Theorem 6.16 for the basis (6.18)

The input of `Schubert` is the code of §6.4: the rank `n ≥ 1`, then the one-based
one-line lists of `u`, `v`, `w`, every positive integer with `b` binary digits written `1^b 0`
followed by its digits (`Encodings.permutationCode`). A label is written as in the proof of the
membership assertion of Theorem 1.1: the partition by its anchor list `e ↦ j(e)` in position
order, then the rows of `𝓔` in nonanchor order.
* `tripleCode u v w`: the input code of a triple.
* `posIdx n`: the order of positions of §2.3, numbering the lower positions `0, …, N - 1`.
* `dataBits`, `labelCode j 𝓔`: the code of a partition and an integer matrix: the common width
  `B` of the entries in unary (`1^B 0`), the anchor indices in fixed width, then the entries in
  row-major order, each a sign bit followed by `B` binary digits. Each pair `(j, 𝓔)` has exactly
  one code.
* `Label.ofData j 𝓔`: the label with anchor map `j` and exponent matrix `𝓔`.
* `ConsistencyInP`: Theorem 6.16 for the basis (6.18) on these codes.
* `numParams_eq_length`: the parameter count is `ℓ(w)`.
-/

@[expose] public section

namespace Counting

open Complexity Encodings BruhatIntervals.TypeA

variable {n d : ℕ}

/-- The one-based one-line list of a permutation. -/
def oneLine (u : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (u i).val + 1

/-- **The input code** of a triple `(u, v; w)` (§6.4): the rank `n`, then the one-based one-line
lists of `u`, `v` and `w`. -/
def tripleCode (u v w : Equiv.Perm (Fin n)) : List Bool :=
  permutationCode n (oneLine u) (oneLine v) (oneLine w)

/-- The order of positions of §2.3 (increasing row, then increasing column), numbering the lower
positions `0, …, N - 1`. -/
noncomputable def posIdx (n : ℕ) : LowerPos n ≃o Fin (numLower n) :=
  (Fintype.orderIsoFinOfCardEq (LowerPos n) rfl).symm

/-- An integer in sign-magnitude form: a sign bit, then `B` binary digits of its absolute value,
least significant first. -/
def intField (B : ℕ) (a : ℤ) : List Bool := decide (a < 0) :: Nat.toBitsLE B a.natAbs

/-- The common width of `k` integers: the largest binary length of their absolute values. -/
def entryWidth (k : ℕ) (ent : ℕ → ℤ) : ℕ :=
  (Finset.range k).sup fun t => (ent t).natAbs.size

/-- The code of `N` anchor indices and `k` integers: the common width `B` in unary (`1^B 0`), the
anchor indices in width `A`, then the integers in sign-magnitude form of width `B + 1`. -/
def dataBits (N A k : ℕ) (anc : ℕ → ℕ) (ent : ℕ → ℤ) : List Bool :=
  List.replicate (entryWidth k ent) true ++ false ::
    ((List.range N).flatMap (fun e => Nat.toBitsLE A (anc e)) ++
      (List.range k).flatMap fun t => intField (entryWidth k ent) (ent t))

/-- The anchor list of a map on positions: the index of `j(e)` for the `e`th position. -/
noncomputable def anchorIdx (j : LowerPos n → LowerPos n) (e : ℕ) : ℕ :=
  if h : e < numLower n then (posIdx n (j ((posIdx n).symm ⟨e, h⟩))).val else 0

/-- A positive dimension below a row-major index. -/
theorem pos_of_lt_mul_self {t : ℕ} (h : t < d * d) : 0 < d :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

/-- The entries of a square matrix in row-major order (zero past the end). -/
def rowMajor (E : Matrix (Fin d) (Fin d) ℤ) (t : ℕ) : ℤ :=
  if h : t < d * d then
    E ⟨t / d, Nat.div_lt_of_lt_mul h⟩ ⟨t % d, Nat.mod_lt _ (pos_of_lt_mul_self h)⟩
  else 0

/-- **The code of a partition and an exponent matrix**: the anchor list of `j` and the entries
of `𝓔`, in the form `dataBits`, with anchor indices of width `size N`. -/
noncomputable def labelCode (j : LowerPos n → LowerPos n) (E : Matrix (Fin d) (Fin d) ℤ) :
    List Bool :=
  dataBits (numLower n) (numLower n).size (d * d) (anchorIdx j) (rowMajor E)

/-- The label with anchor map `j` and zero rows. -/
def Label.ofAnchor (j : LowerPos n → LowerPos n) : Label n d := ⟨j, 0⟩

open Classical in
/-- **The label of a partition and a matrix**: anchor map `j`, and the rows of `𝓔` at the
nonanchor positions in order (zero rows unless there are `d` nonanchor positions). -/
noncomputable def Label.ofData (j : LowerPos n → LowerPos n) (E : Matrix (Fin d) (Fin d) ℤ) :
    Label n d where
  anchor := j
  row e := if h : Fintype.card (Label.ofAnchor (d := d) j).NonAnchor = d ∧ j e ≠ e then
    E ((Fintype.orderIsoFinOfCardEq _ h.1).symm ⟨e, h.2⟩) else 0

/-- **The decision problem of Theorem 6.16**, on the codes of §6.4: the language `test` decides,
for a balanced triple `(u, v; w)` with `u ≤ w` and `v ≤ w` given by its input code, a partition of
the lower positions given by its anchor map `j` (`j(e) ≤ e`, `j(j(e)) = j(e)`), and an integer
matrix `𝓔` of size `ℓ(w)` (`numParams_eq_length`), whether the partition and `𝓔` form a
consistent label for the basis (6.18). -/
def DecidesConsistency (test : Language) : Prop :=
  ∀ (n : ℕ) (u v w : Equiv.Perm (Fin n)), 0 < n →
    (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v →
    (permutationCoxeterSystem n).BruhatLE u w → (permutationCoxeterSystem n).BruhatLE v w →
    ∀ j : LowerPos n → LowerPos n, (∀ e, j e ≤ e) → (∀ e, j (j e) = j e) →
    ∀ E : Matrix (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)))
      (Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))) ℤ,
      (pair (tripleCode u v w) (labelCode j E) ∈ test ↔
        Label.ofData j E ∈ consistentLabels (Fin.revPerm * u) (Fin.revPerm * v)
          (Fin.revPerm * w) stdWeight)

/-- **Theorem 6.16 for the basis (6.18)**: a deterministic polynomial-time procedure (a language
in `P`) decides whether the partition and `𝓔` form a consistent label for the basis (6.18), on
the encoding of the data (`DecidesConsistency`). -/
def ConsistencyInP : Prop :=
  ∃ test : Language, test ∈ P ∧ DecidesConsistency test

/-- For a balanced triple with `u ≤ w` and `v ≤ w` there are `ℓ(w)` parameters. -/
theorem numParams_eq_length (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) =
      (permutationCoxeterSystem n).length w := by
  rw [numParams, paramCount_eq (bruhatLE_rev_mul_iff.2 hu),
    paramCount_eq (bruhatLE_rev_mul_iff.2 hv)]
  have h1 := length_rev_mul_add u
  have h2 := length_rev_mul_add v
  have h3 := length_rev_mul_add w
  omega

end Counting
