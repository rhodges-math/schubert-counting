module

public import SchubertCounting.Paper.CountingPrimeReadCode
public import SchubertCounting.Paper.CountingPrimeOut
public import SchubertCounting.Paper.CountingConsistencyTestCheck

/-!
# The reading at `θ = 0` on strings

The input of the reading is `pair y (true :: leadEnc …)`, with `y = ((w, label), 1^{p₀})`. The
reading (`Counting.primeReader`) takes from `y` the anchor list of the label (`rdAnc`), the
number `m` of classes (`rdNum`) and the column of the anchor of each position (`rdCls`), and
from the output of the leading-data test the size `ℓ` (`rdEll`), the code of `χ` (`rdChi`) and the
entry codes of `C_Σ` (`rdEnt`). Every coordinate is read below the length of the input. The
checks at `θ = 0` (`ReadChecks`) are written on the codes:
* `CodeReg`: `C_num/C_den` regular at `θ = 0` (no coefficient of `C_num` below the lowest degree
  of `C_den`);
* `CodeValZero`, `CodeValPrime`: the value `[θ^w] C_num / [θ^w] C_den` at `θ = 0` vanishes, lies
  in `𝔽_p` (some `c < p` with `[θ^w] C_num = c [θ^w] C_den`, or `[θ^w] C_den = 0`).

This file also decodes the output of the leading-data test (`rdEnt_leadEnc`, entries out of range
read as `[]`) and bounds the degrees involved by the length of the input.
-/

@[expose] public section

namespace Counting

open Complexity Polynomial

/-- The code of the triple in the input of the reading. -/
def rdTrip (z : List Bool) : List Bool := pairFst (pairFst (pairFst z))

/-- The code of the label in the input of the reading. -/
def rdLab (z : List Bool) : List Bool := pairSnd (pairFst (pairFst z))

/-- The prime `p₀`, given in unary. -/
def rdPrime (z : List Bool) : ℕ := (pairSnd (pairFst z)).length

/-- The output of the leading-data test after its first bit. -/
def rdOut (z : List Bool) : List Bool := (pairSnd z).tail

/-- The anchor index of the position of index `e`, read from the code of the label. -/
noncomputable def rdAnc (z : List Bool) (e : ℕ) : ℕ :=
  ancRead (rdTrip z) (checkWord (rdTrip z) (rdLab z)) e

/-- The number `m` of classes: the fixed indices of the anchor list. -/
noncomputable def rdNum (z : List Bool) : ℕ :=
  ((Finset.range (numPos (rdTrip z))).filter fun k => rdAnc z k = k).card

/-- The column of the anchor of the position of index `i`: the fixed indices of the anchor list
below its anchor index. -/
noncomputable def rdCls (z : List Bool) (i : ℕ) : ℕ :=
  ((Finset.range (rdAnc z i)).filter fun k => rdAnc z k = k).card

/-- The size `ℓ`. -/
def rdEll (z : List Bool) : ℕ := (pairFst (rdOut z)).length

/-- The code of the pair `(χ_num, χ_den)`. -/
def rdChi (z : List Bool) : List Bool := pairFst (pairSnd (pairSnd (pairSnd (rdOut z))))

/-- The code of the table of entries of `C_Σ`. -/
def rdTab (z : List Bool) : List Bool := pairSnd (pairSnd (pairSnd (pairSnd (rdOut z))))

/-- The code of the entry of `C_Σ` in row `r` and column `c` (rows `(i, α)` and columns
`(j, β)` numbered `iℓ + α`, `jℓ + β`). -/
def rdEnt (z : List Bool) (r c : ℕ) : List Bool := nthBlock (nthBlock (rdTab z) r) c

/-- The coefficient `i` of a polynomial code vanishes (coordinates below `N`). -/
def CodeCoefZero (N : ℕ) (x : List Bool) (i : ℕ) : Prop := ∀ l < N, polyCoord x i l = 0

/-- `C_num/C_den` is regular at zero, on codes. -/
def CodeReg (N : ℕ) (cn cd : List Bool) : Prop := ∀ i < trailOf cd N, CodeCoefZero N cn i

/-- The value at zero of `C_num/C_den` vanishes, on codes. -/
def CodeValZero (N : ℕ) (cn cd : List Bool) : Prop :=
  CodeCoefZero N cn (trailOf cd N) ∨ CodeCoefZero N cd (trailOf cd N)

/-- The value at zero of `C_num/C_den` lies in `𝔽_p`, on codes. -/
def CodeValPrime (N p : ℕ) (cn cd : List Bool) : Prop :=
  CodeCoefZero N cd (trailOf cd N) ∨
    ∃ c < p, ∀ l < N, polyCoord cn (trailOf cd N) l = c * polyCoord cd (trailOf cd N) l % p

/-- The numerator code of the entry `((i, 0), (j, 0))`. -/
def rdNumC (z : List Bool) (i j : ℕ) : List Bool := pairFst (rdEnt z (i * rdEll z) (j * rdEll z))

/-- The denominator code of the entry `((i, 0), (j, 0))`. -/
def rdDenC (z : List Bool) (i j : ℕ) : List Bool := pairSnd (rdEnt z (i * rdEll z) (j * rdEll z))

/-- **The checks at `θ = 0` on strings**: `ℓ ≥ 1`; every entry regular at zero; `χ(0) ≠ 0`; on
the anchor columns `j < m`, the values at zero lie in `𝔽_p` and vanish off the column of the anchor.
-/
def ReadChecks (z : List Bool) : Prop :=
  0 < rdEll z ∧
    (∀ r < z.length, ∀ c < z.length,
      CodeReg z.length (pairFst (rdEnt z r c)) (pairSnd (rdEnt z r c))) ∧
    ¬ CodeCoefZero z.length (pairFst (rdChi z)) (trailOf (pairSnd (rdChi z)) z.length) ∧
    (∀ i < numPos (rdTrip z), ∀ j < rdNum z,
      CodeValPrime z.length (rdPrime z) (rdNumC z i j) (rdDenC z i j)) ∧
    (∀ i < numPos (rdTrip z), ∀ j < rdNum z, j ≠ rdCls z i →
      CodeValZero z.length (rdNumC z i j) (rdDenC z i j))

open Classical in
/-- **The reading at `θ = 0`**: `true` and the bits `C_{i, cls i}(0) ≠ 0` when the checks pass,
`[false]` otherwise. -/
noncomputable def primeReader (z : List Bool) : List Bool :=
  if ReadChecks z then
    true :: (List.range (numPos (rdTrip z))).map fun i =>
      decide ¬ CodeValZero z.length (rdNumC z i (rdCls z i)) (rdDenC z i (rdCls z i))
  else [false]

section Lists

variable {α : Type*} {t ℓ : ℕ}

private theorem idx_div_mod {i a ℓ : ℕ} (ha : a < ℓ) :
    (i * ℓ + a) / ℓ = i ∧ (i * ℓ + a) % ℓ = a := by
  have hℓ : 0 < ℓ := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt ha, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- If some `k` is less than `t * ℓ`, then `ℓ` is positive. -/
theorem pos_of_lt_mul' {k : ℕ} (h : k < t * ℓ) : 0 < ℓ :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h

private theorem idx_lt {i a : ℕ} (hi : i < t) (ha : a < ℓ) : i * ℓ + a < t * ℓ :=
  (Nat.add_lt_add_left ha _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

/-- A doubly indexed list, flattened, as a list over `Fin (t ℓ)`. -/
theorem flatten_ofFn_eq (g : Fin t → Fin ℓ → α) :
    (List.ofFn fun i => List.ofFn fun a => g i a).flatten =
      List.ofFn fun k : Fin (t * ℓ) =>
        g ⟨k / ℓ, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm t ℓ))⟩
          ⟨k % ℓ, Nat.mod_lt _ (pos_of_lt_mul' k.isLt)⟩ := by
  rw [List.ofFn_mul (m := t) (n := ℓ)]
  congr 1
  congr 1
  funext i
  congr 1
  funext a
  have h := idx_div_mod (i := (i : ℕ)) a.isLt
  congr 1 <;> apply Fin.ext <;> simp [h.1, h.2]

/-- The length of a flattened doubly indexed list. -/
theorem length_flatten_ofFn (g : Fin t → Fin ℓ → α) :
    (List.ofFn fun i => List.ofFn fun a => g i a).flatten.length = t * ℓ := by
  rw [flatten_ofFn_eq, List.length_ofFn]

/-- **Entry `iℓ + a`** of a flattened doubly indexed list. -/
theorem getD_flatten_ofFn (g : Fin t → Fin ℓ → α) (d : α) (i : Fin t) (a : Fin ℓ) :
    (List.ofFn fun i => List.ofFn fun a => g i a).flatten.getD (i * ℓ + a) d = g i a := by
  have hk := idx_lt i.isLt a.isLt
  have h := idx_div_mod (i := (i : ℕ)) a.isLt
  rw [List.getD_eq_getElem _ _ (by rw [length_flatten_ofFn]; exact hk)]
  simp only [flatten_ofFn_eq, List.getElem_ofFn]
  congr 1 <;> apply Fin.ext <;> simp [h.1, h.2]

/-- Entries past the end of a flattened doubly indexed list are the default. -/
theorem getD_flatten_ofFn_ge (g : Fin t → Fin ℓ → α) (d : α) {k : ℕ} (hk : t * ℓ ≤ k) :
    (List.ofFn fun i => List.ofFn fun a => g i a).flatten.getD k d = d :=
  List.getD_eq_default _ _ (by rw [length_flatten_ofFn]; exact hk)

/-- An entry of a list code has length at most that of the code. -/
theorem length_getD_le_listEnc (l : List (List Bool)) (k : ℕ) :
    (l.getD k []).length ≤ (listEnc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [listEnc_cons, pair_length]
    cases k with
    | zero => simp; omega
    | succ k => simp only [List.getD_cons_succ]; have := ih k; omega

/-- A list code is at least as long as its list. -/
theorem length_le_listEnc (l : List (List Bool)) : l.length ≤ (listEnc l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [listEnc_cons, pair_length, List.length_cons]; omega

/-- The empty string has only empty blocks. -/
theorem nthBlock_nil (k : ℕ) : nthBlock [] k = [] := by
  rw [nthBlock, pairSnd_iterate_nil]
  rfl

end Lists

section Decode

variable {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} (hq : q.Monic) {r s t ℓ : ℕ}
  (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) (AdjoinRoot q)) (χn χd : (AdjoinRoot q)[X])
  (Cn Cd : Fin t × Fin ℓ → Fin s × Fin ℓ → (AdjoinRoot q)[X]) (y : List Bool)

/-- The output read by the reading. -/
theorem rdOut_leadEnc : rdOut (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) =
    leadEnc hq ℓ Z χn χd Cn Cd := by
  simp [rdOut]

/-- The size `ℓ` read. -/
theorem rdEll_leadEnc : rdEll (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) = ℓ := by
  rw [rdEll, rdOut_leadEnc]
  simp [leadEnc]

/-- The code of `χ` read. -/
theorem rdChi_leadEnc : rdChi (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) =
    pair (extPolyEnc hq χn) (extPolyEnc hq χd) := by
  rw [rdChi, rdOut_leadEnc]
  simp [leadEnc]

/-- The table of `C_Σ` read. -/
theorem rdTab_leadEnc : rdTab (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) =
    listEnc (List.ofFn fun i => List.ofFn fun α => listEnc ((List.ofFn fun j =>
      List.ofFn fun β => pair (extPolyEnc hq (Cn (i, α) (j, β)))
        (extPolyEnc hq (Cd (i, α) (j, β)))).flatten)).flatten := by
  rw [rdTab, rdOut_leadEnc]
  simp [leadEnc]

/-- **The entry codes** of `C_Σ` read. -/
theorem rdEnt_leadEnc (i : Fin t) (α : Fin ℓ) (j : Fin s) (β : Fin ℓ) :
    rdEnt (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) (i * ℓ + α) (j * ℓ + β) =
      pair (extPolyEnc hq (Cn (i, α) (j, β))) (extPolyEnc hq (Cd (i, α) (j, β))) := by
  rw [rdEnt, rdTab_leadEnc, nthBlock_listEnc, getD_flatten_ofFn, nthBlock_listEnc,
    getD_flatten_ofFn]

/-- Rows past the end read as `[]`. -/
theorem rdEnt_leadEnc_row {k c : ℕ} (hk : t * ℓ ≤ k) :
    rdEnt (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) k c = [] := by
  rw [rdEnt, rdTab_leadEnc, nthBlock_listEnc, getD_flatten_ofFn_ge _ _ hk, nthBlock_nil]

/-- Columns past the end read as `[]`. -/
theorem rdEnt_leadEnc_col (i : Fin t) (α : Fin ℓ) {c : ℕ} (hc : s * ℓ ≤ c) :
    rdEnt (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)) (i * ℓ + α) c = [] := by
  rw [rdEnt, rdTab_leadEnc, nthBlock_listEnc, getD_flatten_ofFn, nthBlock_listEnc,
    getD_flatten_ofFn_ge _ _ hc]

/-- A polynomial code has more blocks than the degree. -/
theorem natDegree_lt_extPolyEnc (P : (AdjoinRoot q)[X]) :
    P.natDegree < (extPolyEnc hq P).length := by
  have h := length_le_listEnc ((List.range (P.natDegree + 1)).map fun i => extEnc hq (P.coeff i))
  simp only [List.length_map, List.length_range] at h
  rw [extPolyEnc]
  omega

/-- The output is shorter than the input of the reading. -/
theorem length_leadEnc_lt : (leadEnc hq ℓ Z χn χd Cn Cd).length <
    (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length := by
  simp only [pair_length, List.length_cons]
  omega

/-- **The degrees of `q` and `χ`** are below the length of the input. -/
theorem degrees_chi_lt :
    q.natDegree < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length ∧
      χn.natDegree < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length ∧
      χd.natDegree < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length := by
  have hL := length_leadEnc_lt hq Z χn χd Cn Cd y
  have hq' := length_le_listEnc
    ((List.range (q.natDegree + 1)).map fun i => List.replicate (q.coeff i).val true)
  have h1 := natDegree_lt_extPolyEnc hq χn
  have h2 := natDegree_lt_extPolyEnc hq χd
  simp only [List.length_map, List.length_range] at hq'
  have hq2 : (listEnc ((List.range (q.natDegree + 1)).map fun i =>
      List.replicate (q.coeff i).val true)).length ≤ (leadEnc hq ℓ Z χn χd Cn Cd).length := by
    simp only [leadEnc, pair_length]; omega
  have hc : (extPolyEnc hq χn).length + (extPolyEnc hq χd).length ≤
      (leadEnc hq ℓ Z χn χd Cn Cd).length := by
    simp only [leadEnc, pair_length]; omega
  refine ⟨by omega, by omega, by omega⟩

/-- **The table and its rows are shorter than the input**, and so are the degrees of the
entries; the row and column numbers `iℓ + α`, `jℓ + β` are below the length of the input. -/
theorem entries_lt (i : Fin t) (α : Fin ℓ) (j : Fin s) (β : Fin ℓ) :
    (i : ℕ) * ℓ + α < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length ∧
      (j : ℕ) * ℓ + β < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length ∧
      (Cn (i, α) (j, β)).natDegree < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length ∧
      (Cd (i, α) (j, β)).natDegree < (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd)).length := by
  have hL := length_leadEnc_lt hq Z χn χd Cn Cd y
  have hT : (rdTab (pair y (true :: leadEnc hq ℓ Z χn χd Cn Cd))).length ≤
      (leadEnc hq ℓ Z χn χd Cn Cd).length := by
    simp only [rdTab, rdOut_leadEnc]
    exact (pairSnd_length_le _).trans ((pairSnd_length_le _).trans
      ((pairSnd_length_le _).trans (pairSnd_length_le _)))
  rw [rdTab_leadEnc] at hT
  set ents := (List.ofFn fun j => List.ofFn fun β => pair (extPolyEnc hq (Cn (i, α) (j, β)))
        (extPolyEnc hq (Cd (i, α) (j, β)))).flatten with hents
  set rows := (List.ofFn fun i => List.ofFn fun α => listEnc ((List.ofFn fun j =>
      List.ofFn fun β => pair (extPolyEnc hq (Cn (i, α) (j, β)))
        (extPolyEnc hq (Cd (i, α) (j, β)))).flatten)).flatten with hrows
  have hR := length_le_listEnc rows
  have hRl : rows.length = t * ℓ := length_flatten_ofFn _
  have hrow := length_getD_le_listEnc rows (i * ℓ + α)
  have hrowE : rows.getD (i * ℓ + α) [] = listEnc ents := by rw [hrows, getD_flatten_ofFn]
  rw [hrowE] at hrow
  have hE := length_le_listEnc ents
  have hEl : ents.length = s * ℓ := length_flatten_ofFn _
  have hent := length_getD_le_listEnc ents (j * ℓ + β)
  have hentE : ents.getD (j * ℓ + β) [] = pair (extPolyEnc hq (Cn (i, α) (j, β)))
      (extPolyEnc hq (Cd (i, α) (j, β))) := by rw [hents, getD_flatten_ofFn]
  rw [hentE, pair_length] at hent
  have h1 := natDegree_lt_extPolyEnc hq (Cn (i, α) (j, β))
  have h2 := natDegree_lt_extPolyEnc hq (Cd (i, α) (j, β))
  have hi := idx_lt i.isLt α.isLt
  have hj := idx_lt j.isLt β.isLt
  refine ⟨by omega, by omega, by omega, by omega⟩

end Decode

end Counting
