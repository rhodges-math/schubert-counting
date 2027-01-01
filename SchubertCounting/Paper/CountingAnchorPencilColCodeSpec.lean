module

public import SchubertCounting.Paper.CountingAnchorPencilColCode
public import SchubertCounting.Paper.CountingAnchorPencilColPencil
public import SchubertCounting.Paper.CountingFixedJoinZeroPencilSpec

/-!
# The written pencil is the pencil of Lemma 6.10

On the input of a balanced triple and a label, the strings of `CountingAnchorPencilColCode` are
the codes, read by Theorem 6.12, of the pencil `A` of Lemma 6.10 over a field of characteristic
two, of its rows `ρ_p` (for the lower positions in order) and of its column `σ`.

* `rowSquarePencil_eq_bit`: the coefficients of the update square are the coded bits.
* `colBit_inner`, `colBit_last_col`, `colBit_last_row`: the coefficient bits of `A` inside the
  update square, in the column of `D` and in the equation prescribing `D`.
-/

@[expose] public section

namespace Counting.AnchorColumn

open Incidence PrimeChart OrderIncidenceCode UpdSystem VecVer FPLinearAlgebra FixedJoin
  AnchorPencil BruhatIntervals.TypeA Matrix

variable {n : ℕ}

private theorem entryCoeff_map {R α β : Type*} [Ring R] [DecidableEq α] [DecidableEq β] {m : ℕ}
    (f : α → β) (hf : Function.Injective f) (index : Fin m → α) (sign : Fin m → R)
    (l : Option α) (e : UEntry m) :
    entryCoeff (f ∘ index) sign (l.map f) e = entryCoeff index sign l e := by
  cases e with
  | zero => rfl
  | one => simp only [entryCoeff, Option.map_eq_none_iff]
  | neg => simp only [entryCoeff, Option.map_eq_none_iff]
  | par t =>
    simp only [entryCoeff, Function.comp_apply]
    rcases l with _ | l
    · rfl
    · simp only [Option.map_some, Option.some.injEq, hf.eq_iff]

private theorem originalLetter_injective (a a' z : Equiv.Perm (Fin n)) {d : ℕ} :
    Function.Injective (originalLetter a a' z (d := d)) := by
  rintro (x | x) (y | y) h <;> simp_all [originalLetter]

/-- The update square of the anchor equations inside the completed incidence pencil. -/
private theorem rowSquarePencil_eq_completed {R : Type*} [Ring R] (a a' z : Equiv.Perm (Fin n))
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n) (l : Option (ChartLetter a a' z))
    (i j : RowSquareIndex a a' z) :
    (rowSquarePencil a a' z obs l : Matrix _ _ R) i j =
      (completedPencil a a' z 0 (l.map (originalLetter a a' z)) : Matrix _ _ R)
        (Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ obs) Fin.elim0) i) (originalColumn a a' z j) := by
  classical
  have hver := ver_updateSystem a a' z (fun i => (allowedNumber z i).val) obs
  rcases i with t | (p | p)
  · have he : (updateSystem (schedule a a' z) obs).entry (.inl t) j =
        (updateSystem (schedule a a' z) fun i => (allowedNumber z i).val).entry (.inl t) j := by
      simp only [UpdSystem.entry, hver]
      rfl
    rcases j with t' | (q | q)
    · simp only [rowSquarePencil, completedPencil, Sum.elim_inl, originalColumn, he]
      exact (entryCoeff_map _ (originalLetter_injective a a' z) _ _ l _).symm
    · simp only [rowSquarePencil, completedPencil, Sum.elim_inl, originalColumn, he]
      exact (entryCoeff_map _ (originalLetter_injective a a' z) _ _ l _).symm
    · exact q.elim0
  · have hpiv : (updateSystem (schedule a a' z) obs).piv p = (lowerNumber n).symm (obs p) := rfl
    rcases j with t' | (q | q)
    · simp only [rowSquarePencil, completedPencil, Sum.elim_inl, Sum.elim_inr, hpiv,
        Function.comp_apply, originalColumn, UpdSystem.entry, hver, entryCoeff,
        Option.map_eq_none_iff]
      split_ifs <;> simp_all
    · simp only [rowSquarePencil, completedPencil, Sum.elim_inl, Sum.elim_inr, hpiv,
        Function.comp_apply, originalColumn, UpdSystem.entry, hver, entryCoeff,
        Option.map_eq_none_iff]
      split_ifs <;> simp_all
    · exact q.elim0
  · exact p.elim0

section Bits

variable {y : List Bool} {l i j : ℕ}

/-- The coefficient bits of the pencil of Lemma 6.10 inside the update square. -/
theorem colBit_inner (hi : i < pencilSize y) (hj : j < pencilSize y) :
    colBit y l i j ↔ (l ≤ nPar y 0 ∧ coefficientBit y 0 i j (ancPos y (i - changeCount y)) l ∨
      nPar y 0 + nAl y < l ∧
        coefficientBit y 0 i j (ancPos y (i - changeCount y)) (l - nAl y)) := by
  unfold colBit
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩)
    · exact h
    · omega
    · omega
  · exact fun h => Or.inl (And.intro hi (And.intro hj h))

/-- The coefficient bits of the pencil of Lemma 6.10 in the column of `D`: the letter `t_a` in
the anchor equation of `a`. -/
theorem colBit_last_col (hi : i < pencilSize y) :
    colBit y l i (pencilSize y) ↔ (nPar y 0 < l ∧ l ≤ nPar y 0 + nAl y ∧
      i = changeCount y + (l - nPar y 0 - 1)) := by
  unfold colBit
  constructor
  · rintro (⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
    · omega
    · exact h
    · omega
  · exact fun h => Or.inr (Or.inl ⟨hi, rfl, h⟩)

/-- The coefficient bits of the pencil of Lemma 6.10 in the equation prescribing `D`: the
constant `1` in the column of `D`. -/
theorem colBit_last_row :
    colBit y l (pencilSize y) j ↔ (j = pencilSize y ∧ l = 0) := by
  unfold colBit
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · omega
    · exact h
  · exact fun h => Or.inr (Or.inr ⟨rfl, h⟩)

end Bits

section Spec

variable (u v w : Equiv.Perm (Fin n)) {y : List Bool} (hy : tripOf y = tripleCode u v w)
  (hn : 0 < n)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Sch" => schedule α α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ

/-- The index `x` of the update square has column number `x`. -/
theorem columnNumber_rowIdx (x : Fin ((Sch).length + M)) :
    columnNumber (rowIdx u v w x) = x.val := by
  refine Fin.addCases (fun t => ?_) (fun p => ?_) x
  · simp only [rowIdx, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
    rfl
  · simp only [rowIdx, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr]
    rfl

/-- The initial unknown number `a` comes after the update unknowns. -/
theorem rowIdx_eq_initial_iff (x : Fin ((Sch).length + M)) (a : Fin M) :
    rowIdx u v w x = .inr (.inl a) ↔ x.val = (Sch).length + a.val := by
  have hc := columnNumber_rowIdx u v w x
  constructor
  · intro h
    rw [h] at hc
    exact hc.symm
  · intro h
    exact columnNumber_injective _ _ (hc.trans h)

include hy hn in
open Classical in
/-- The coefficients of the update square of the anchor equations are the coded bits in
characteristic two. -/
theorem rowSquarePencil_eq_bit (K : Type) [Field K] (hNeg : (-1 : K) = 1) {d : ℕ}
    (L : Label n d) (read : ℕ → ℕ)
    (hRead : ∀ p, read p.val = (posIdx n (anchorObs ζ L p)).val)
    (l : Option (ChartLetter α α′ ζ)) (x x' : Fin ((Sch).length + M)) :
    (rowSquarePencil α α′ ζ (anchorObs ζ L) l : Matrix _ _ K) (rowIdx u v w x)
        (rowIdx u v w x') =
      if coefficientBit y 0 x.val x'.val (read (x.val - changeCount y))
        (coefficientNumber (d := 0) (l.map (originalLetter α α′ ζ))) then 1 else 0 := by
  have h := rowCoefficient_eq (d := 0) u v w hy hn hNeg (anchorObs ζ L) read hRead
    (rowIdx u v w x) (rowIdx u v w x') (l.map (originalLetter α α′ ζ))
  rw [columnNumber_rowIdx, columnNumber_rowIdx] at h
  exact (rowSquarePencil_eq_completed α α′ ζ (anchorObs ζ L) l _ _).trans h

end Spec

end Counting.AnchorColumn
