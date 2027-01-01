module

public import SchubertCounting.BruhatIntervals.Words.Subword
public import Mathlib.Data.Fintype.Card

/-!
# Lexicographic order of retained positions

At the first position where two Boolean subexpressions differ, the subexpression retaining that
position comes first. On subexpressions retaining the same number of letters, this is exactly the
lexicographic order on their increasing tuples of retained positions. It is a strict
order.

## Main definitions

* `Subexpression.LexEarlier`: the first differing position is retained in the earlier mask.

## Main results

* `Subexpression.lexEarlier_irrefl`, `Subexpression.lexEarlier_trans`: the order is irreflexive
  and transitive.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), Section 2.2.
-/

@[expose] public section

namespace BruhatIntervals.Subexpression

variable {S : Type*} {word : List S}

/-- At the first different position, the earlier subexpression retains its letter. -/
def LexEarlier (first second : Subexpression word) : Prop :=
  ∃ p : Fin word.length, first.choiceAt p = true ∧ second.choiceAt p = false ∧
    ∀ q : Fin word.length, q < p → first.choiceAt q = second.choiceAt q

/-- A subexpression cannot be lexicographically earlier than itself. -/
theorem lexEarlier_irrefl (expression : Subexpression word) : ¬LexEarlier expression expression
    := by
  rintro ⟨p, htrue, hfalse, _⟩
  have : true = false := htrue.symm.trans hfalse
  cases this

/-- The first-differing-position order of subexpressions is transitive. -/
theorem lexEarlier_trans {first second third : Subexpression word}
    (hfirst : LexEarlier first second) (hsecond : LexEarlier second third) :
    LexEarlier first third := by
  obtain ⟨p, hptrue, hpfalse, hbeforep⟩ := hfirst
  obtain ⟨q, hqtrue, hqfalse, hbeforeq⟩ := hsecond
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · refine ⟨p, hptrue, (hbeforeq p hpq).symm.trans hpfalse, ?_⟩
    intro r hr
    exact (hbeforep r hr).trans (hbeforeq r (lt_trans hr hpq))
  · subst q
    have : true = false := hqtrue.symm.trans hpfalse
    cases this
  · refine ⟨q, (hbeforep q hqp).trans hqtrue, hqfalse, ?_⟩
    intro r hr
    exact (hbeforep r (lt_trans hr hqp)).trans (hbeforeq r hr)

end BruhatIntervals.Subexpression
