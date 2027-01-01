module

public import SchubertCounting.Paper.CountingRankPathEquations
public import SchubertCounting.Paper.CountingRankValuations
public import SchubertCounting.Paper.CountingRankLabelCodes
public import SchubertCounting.SeriesFields.Main

/-! # Puiseux monomials for the numerically checked path values -/

@[expose] public section

namespace Counting.RankExample.PathValuation

open SeriesFields IterPuiseux

local notation "N" => numLower 14
local notation "K" => IterPuiseux N
local notation "v" => IterPuiseux.val N
local notation "a" => Fin.revPerm * exampleU
local notation "z" => exampleZ

/-- Read scaled integer digits as rational Monge coordinates. -/
def unscaleRow (second : Bool) (r : ValueRow) : Fin N → ℚ :=
  fun j => (r (j.cast example_numLower) : ℚ) / scale second

/-- The scale of the digits is positive. -/
theorem scale_pos (second : Bool) : (0 : ℚ) < scale second := by
  cases second <;> decide

/-- Reading digits as coordinates is additive. -/
theorem unscaleRow_add (second : Bool) (r t : ValueRow) :
    unscaleRow second (r + t) = unscaleRow second r + unscaleRow second t := by
  funext i
  simp [unscaleRow, add_div]

/-- The zero row reads as the zero coordinates. -/
theorem unscaleRow_zero (second : Bool) : unscaleRow second 0 = 0 := by
  funext i
  simp [unscaleRow]

/-- Dividing by the positive common scale preserves lexicographic order. -/
theorem unscaleRow_lt (second : Bool) {r t : ValueRow} (h : toLex r < toLex t) :
    toLex (unscaleRow second r) < toLex (unscaleRow second t) := by
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨i.cast example_numLower.symm, ?_, ?_⟩
  · intro j hj
    have hji : j.cast example_numLower < i := by simpa only [Fin.lt_def, Fin.val_cast] using hj
    change (r (j.cast example_numLower) : ℚ) / scale second =
      (t (j.cast example_numLower) : ℚ) / scale second
    have hEq : r (j.cast example_numLower) = t (j.cast example_numLower) := hi _ hji
    rw [hEq]
  · change (r ((i.cast example_numLower.symm).cast example_numLower) : ℚ) / scale second <
      (t ((i.cast example_numLower.symm).cast example_numLower) : ℚ) / scale second
    rw [Fin.cast_cast, Fin.cast_eq_self]
    exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (scale_pos second)

/-- The parameter monomials at the values recovered from the path. -/
noncomputable def examplePathParameters (second : Bool) (i : Fin exampleParamCount) : K :=
  IterPuiseux.monomial N (unscaleRow second (parameterRow second (i.cast example_numParams)))

/-- The integral digits of a variable's prescribed path value. -/
def profileValue (second : Bool) (p : ExampleProfile) : ValueRow :=
  fun j => scale second * rowAt mongeRow p.root j + exponentValue second p j

/-- The nonzero scale for a path variable, with the propagated value. -/
noncomputable def profileScale (second : Bool) (p : ExampleProfile) : K :=
  IterPuiseux.monomial N (unscaleRow second (profileValue second p))

/-- The value of an unsigned chart letter, extended by the unit outside the chart. -/
private theorem examplePathLetter_eq (second : Bool) (j : ℕ) :
    (if j < 16 then xPart (paramCount a z) (examplePathParameters second) j
      else yPart (paramCount a z) (examplePathParameters second) (j-16)) =
        IterPuiseux.monomial N (unscaleRow second (letterValue second (some j))) := by
  have hCount : paramCount a z = 16 := (Incidence.chartSteps_length _ _).symm.trans
    example_chart_lengths.1
  rw [hCount]
  by_cases hj : j < 16
  · have hb : j < 60 := by omega
    have hd : j < exampleParamCount := example_numParams.symm ▸ hb
    rw [ite_eq_left hj, xPart, dite_eq_left ⟨hd, hj⟩]
    simp only [letterValue, rowAt, dite_eq_left hb, examplePathParameters]
    rfl
  · have hIndex : 16 + (j - 16) = j := Nat.add_sub_of_le (Nat.le_of_not_gt hj)
    rw [ite_eq_right hj, yPart, hIndex]
    by_cases hb : j < 60
    · have hd : j < exampleParamCount := example_numParams.symm ▸ hb
      simp only [dite_eq_left hd, letterValue, rowAt, dite_eq_left hb, examplePathParameters]
      rfl
    · have hd : ¬ j < exampleParamCount := example_numParams.symm ▸ hb
      simp only [dite_eq_right hd, letterValue, rowAt, dite_eq_right hb, unscaleRow_zero,
        IterPuiseux.monomial_zero]

/-- The signed update term when its variable is replaced by its scale. -/
noncomputable def scaledTerm (second : Bool) (t : ExampleTerm) (p : ExampleProfile) : K :=
  t.scalar (xPart (paramCount a z) (examplePathParameters second))
    (yPart (paramCount a z) (examplePathParameters second)) * profileScale second p

private theorem val_exampleTerm_scalar (second : Bool) (t : ExampleTerm) :
    v (t.scalar (xPart (paramCount a z) (examplePathParameters second))
      (yPart (paramCount a z) (examplePathParameters second))) =
      ((toLex (unscaleRow second (letterValue second t.letter)) : Lex (Fin N → ℚ)) :
        WithTop (Lex (Fin N → ℚ))) := by
  unfold ExampleTerm.scalar
  rw [AddValuation.map_mul]
  have hs : v (if t.negative then (-1 : K) else 1) = 0 := by
    cases t.negative <;> simp [AddValuation.map_neg]
  rw [hs, zero_add]
  cases h : t.letter with
  | none => simp only [Option.map_none, Option.getD_none, AddValuation.map_one, letterValue,
      unscaleRow_zero, toLex_zero, WithTop.coe_zero]
  | some j =>
    simp only [Option.map_some, Option.getD_some, examplePathLetter_eq, val_monomial]

/-- The numeric term comparisons are comparisons of the normalized Puiseux monomial terms
themselves. -/
theorem val_scaledTerm (second : Bool) (t : ExampleTerm) (p : ExampleProfile) :
    v (scaledTerm second t p) =
      ((toLex (unscaleRow second (termValue second p t)) : Lex (Fin N → ℚ)) :
        WithTop (Lex (Fin N → ℚ))) := by
  rw [scaledTerm, AddValuation.map_mul, val_exampleTerm_scalar, profileScale, val_monomial,
    ← WithTop.coe_add]
  change ((toLex (unscaleRow second (letterValue second t.letter) +
    unscaleRow second (profileValue second p)) : Lex (Fin N → ℚ)) : WithTop (Lex (Fin N → ℚ))) = _
  have he : letterValue second t.letter + profileValue second p = termValue second p t := by
    funext i
    exact add_comm _ _
  rw [← unscaleRow_add, he]

/-- A scaled term is nonzero. -/
theorem scaledTerm_ne_zero (second : Bool) (t : ExampleTerm) (p : ExampleProfile) :
    scaledTerm second t p ≠ 0 := by
  apply (IterPuiseux.val N).ne_top_iff.mp
  rw [val_scaledTerm]
  exact WithTop.coe_ne_top

/-- Equal retained values give a nonzero coefficient on reduction. -/
theorem val_scaledTerm_ratio_eq_zero (second : Bool) (t u : ExampleTerm) (p q : ExampleProfile)
    (h : termValue second p t = termValue second q u) :
    v (scaledTerm second t p / scaledTerm second u q) = 0 := by
  rw [AddValuation.map_div, val_scaledTerm, val_scaledTerm, h]
  exact (LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_iff_ne_top).2 WithTop.coe_ne_top

/-- A strict omitted value gives a zero coefficient on reduction. -/
theorem val_scaledTerm_ratio_pos (second : Bool) (t u : ExampleTerm) (p q : ExampleProfile)
    (h : toLex (termValue second q u) < toLex (termValue second p t)) :
    0 < v (scaledTerm second t p / scaledTerm second u q) := by
  rw [AddValuation.map_div, LinearOrderedAddCommGroupWithTop.sub_pos, val_scaledTerm,
    val_scaledTerm]
  exact Or.inl (WithTop.coe_lt_coe.mpr (unscaleRow_lt second h))

end Counting.RankExample.PathValuation
