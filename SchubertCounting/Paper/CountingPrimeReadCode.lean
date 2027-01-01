module

public import SchubertCounting.Paper.CountingPrimeLeadingFP

/-!
# Reading the codes of the output of the leading-data test

The output of the leading-data test (`leadEnc`) is built from `pair` and `listEnc`. Entry `k` of a
list code is `nthBlock x k` (`[]` past its end); the coordinates of an element of `𝔽_p[X]/(q)`
are the lengths of the entries of its code (`extCoord`), and those of the coefficients of a
polynomial over it are `polyCoord`. Past the end, every coordinate reads as zero, so tests may
range over any bound above the sizes involved. The tests at `θ = 0` in these terms:
* `extCoord_eq_iff`, `extCoord_zero_iff`: equality and vanishing of elements;
* `extCoord_algebraMap_mul`: multiples by `c ∈ 𝔽_p` are coordinatewise;
* `trailOf_extPolyEnc`: the lowest degree of a polynomial (`0` for the zero polynomial), as the
  number of indices below which every coefficient vanishes.
-/

@[expose] public section

namespace Counting

open Complexity Polynomial

/-- Entry `k` of a list code: the first block after dropping `k` blocks. -/
def nthBlock (x : List Bool) (k : ℕ) : List Bool := pairFst (pairSnd^[k] x)

/-- A list code is a `pair` of its first entry and the code of the rest. -/
theorem listEnc_cons (a : List Bool) (l : List (List Bool)) :
    listEnc (a :: l) = pair a (listEnc l) := by
  simp [listEnc, pair]

/-- Dropping blocks shortens. -/
theorem pairSnd_iterate_length_le (x : List Bool) (k : ℕ) : (pairSnd^[k] x).length ≤ x.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (pairSnd_length_le _).trans ih

/-- The empty string has no blocks. -/
theorem pairSnd_iterate_nil (k : ℕ) : pairSnd^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- **Entries of a list code**; past the end, `[]`. -/
theorem nthBlock_listEnc (l : List (List Bool)) (k : ℕ) : nthBlock (listEnc l) k = l.getD k [] := by
  induction l generalizing k with
  | nil => rw [nthBlock, show listEnc [] = [] from rfl, pairSnd_iterate_nil]; rfl
  | cons a l ih =>
    cases k with
    | zero => simp [nthBlock, listEnc_cons]
    | succ k => rw [nthBlock, Function.iterate_succ_apply, listEnc_cons, pairSnd_pair]; exact ih k

/-- Coordinate `i` of an element code. -/
def extCoord (x : List Bool) (i : ℕ) : ℕ := (nthBlock x i).length

/-- Coordinate `l` of coefficient `i` of a polynomial code. -/
def polyCoord (x : List Bool) (i l : ℕ) : ℕ := extCoord (nthBlock x i) l

variable {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} (hq : q.Monic)

include hq in
/-- The representative of an element has no terms from `deg q` on. -/
theorem coeff_modByMonicHom (x : AdjoinRoot q) {i : ℕ} (hi : q.natDegree ≤ i) :
    (AdjoinRoot.modByMonicHom hq x).coeff i = 0 := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [AdjoinRoot.modByMonicHom_mk]
    refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt f hq).trans_le ?_)
    rw [degree_eq_natDegree hq.ne_zero]
    exact_mod_cast hi

/-- **Coordinates of an element**, for every index. -/
theorem extCoord_extEnc (x : AdjoinRoot q) (i : ℕ) :
    extCoord (extEnc hq x) i = ((AdjoinRoot.modByMonicHom hq x).coeff i).val := by
  rw [extCoord, extEnc, nthBlock_listEnc]
  by_cases hi : i < q.natDegree
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_modByMonicHom hq x (not_lt.1 hi)]
    simp

/-- **Equality of elements** is coordinatewise, below any bound `N ≥ deg q`. -/
theorem extCoord_eq_iff {N : ℕ} (hN : q.natDegree ≤ N) (x y : AdjoinRoot q) :
    x = y ↔ ∀ i < N, extCoord (extEnc hq x) i = extCoord (extEnc hq y) i := by
  refine ⟨fun h _ _ => by rw [h], fun h => ?_⟩
  refine (AdjoinRoot.mk_leftInverse hq).injective ?_
  ext i : 2
  by_cases hi : i < N
  · have := h i hi
    rw [extCoord_extEnc, extCoord_extEnc] at this
    exact ZMod.val_injective p this
  · rw [coeff_modByMonicHom hq x (hN.trans (not_lt.1 hi)),
      coeff_modByMonicHom hq y (hN.trans (not_lt.1 hi))]

/-- **Vanishing of an element** is coordinatewise. -/
theorem extCoord_zero_iff {N : ℕ} (hN : q.natDegree ≤ N) (x : AdjoinRoot q) :
    x = 0 ↔ ∀ i < N, extCoord (extEnc hq x) i = 0 := by
  rw [extCoord_eq_iff hq hN]
  simp only [extCoord_extEnc, map_zero, coeff_zero, ZMod.val_zero]

/-- **Multiples by `𝔽_p`** are coordinatewise. -/
theorem extCoord_algebraMap_mul (c : ZMod p) (y : AdjoinRoot q) (i : ℕ) :
    extCoord (extEnc hq (algebraMap (ZMod p) (AdjoinRoot q) c * y)) i =
      c.val * extCoord (extEnc hq y) i % p := by
  rw [extCoord_extEnc, extCoord_extEnc, ← Algebra.smul_def, map_smul,
    AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, ZMod.val_mul]

/-- **Coordinates of the coefficients of a polynomial**, for every index. -/
theorem polyCoord_extPolyEnc (P : (AdjoinRoot q)[X]) (i l : ℕ) :
    polyCoord (extPolyEnc hq P) i l = extCoord (extEnc hq (P.coeff i)) l := by
  rw [polyCoord, extPolyEnc, nthBlock_listEnc]
  by_cases hi : i < P.natDegree + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega),
      extCoord_extEnc, map_zero, coeff_zero, ZMod.val_zero]
    simp [extCoord, nthBlock, pairSnd_iterate_nil]
    rfl

open Classical in
/-- The lowest degree read off a polynomial code, below the bound `N`: the number of indices
`i < N` below which (inclusive) all coefficients vanish, when some coefficient is nonzero. -/
noncomputable def trailOf (x : List Bool) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => (∀ j ≤ i, ∀ l < N, polyCoord x j l = 0) ∧
    ∃ k < N, ∃ l < N, polyCoord x k l ≠ 0).card

/-- **The lowest degree** of a polynomial from its code, for `N` above its degree and `deg q`. -/
theorem trailOf_extPolyEnc {N : ℕ} (hN : q.natDegree ≤ N) (P : (AdjoinRoot q)[X])
    (hP : P.natDegree < N) : trailOf (extPolyEnc hq P) N = P.natTrailingDegree := by
  have hz : ∀ j, (∀ l < N, polyCoord (extPolyEnc hq P) j l = 0) ↔ P.coeff j = 0 := fun j => by
    simp only [polyCoord_extPolyEnc, ← extCoord_zero_iff hq hN]
  unfold trailOf
  by_cases h0 : P = 0
  · subst h0
    have hno : ¬ ∃ k < N, ∃ l < N, polyCoord (extPolyEnc hq 0) k l ≠ 0 := by
      rintro ⟨k, -, l, hl, h⟩
      exact h (((hz k).2 (coeff_zero k)) l hl)
    rw [natTrailingDegree_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ h => hno h.2
  · have hex : ∃ k < N, ∃ l < N, polyCoord (extPolyEnc hq P) k l ≠ 0 := by
      refine ⟨P.natDegree, hP, ?_⟩
      by_contra h
      exact h0 (leadingCoeff_eq_zero.1 ((hz _).1 fun l hl => by_contra fun h' => h ⟨l, hl, h'⟩))
    have htd : P.natTrailingDegree ≤ P.natDegree := natTrailingDegree_le_natDegree P
    rw [← Finset.card_range P.natTrailingDegree]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hz, hex, and_true]
    constructor
    · rintro ⟨-, h⟩
      by_contra hi
      exact (trailingCoeff_ne_zero.2 h0) (h _ (not_lt.1 hi))
    · intro hi
      exact ⟨by omega, fun j hj => coeff_eq_zero_of_lt_natTrailingDegree (by omega)⟩

end Counting
