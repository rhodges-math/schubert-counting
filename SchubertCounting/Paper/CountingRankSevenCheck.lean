module

public import SchubertCounting.Paper.CountingRankSevenInverse

/-!
# The finite consistency test for the rank-seven labels

For a label `sevenLabel k` and a basis `ω`, the certificate consists of the label values
`Q = Q_{ω,L}` of (2.37) and the residual values `R_p = ω_p - V_p Q`, both as rational tables.
`seven_consistent_of_checks` reduces consistency to three finite checks: `Q` solves (2.37),
`R` is the stated residual, and `R_p < R_a` for every anchor `a ≠ a(p)` in the support of
`Inc(1) Inc_𝒜(1)⁻¹` (the criterion of Lemma 2.42).
-/

@[expose] public section

namespace Counting.RankSeven

/-- The label values `Q` read from a table, by parameter and coordinate. -/
def valTab {b : ℕ} (T : List (List ℚ)) (i : Fin sevenD) (t : Fin b) : ℚ :=
  ratTab T i.val t.val

/-- The residual values read from a table, by position and coordinate. -/
def resTab {b : ℕ} (T : List (List ℚ)) (p : LowerPos 7) (t : Fin b) : ℚ :=
  ratTab T (pidx p) t.val

/-- **Consistency from the finite checks.** -/
theorem seven_consistent_of_checks {b : ℕ} (k : Fin 4) (ω : LowerPos 7 → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) (Q R : List (List ℚ))
    (hQ : ∀ e, (sevenLabel k).anchor e ≠ e →
      rowVal (valTab Q) ((sevenLabel k).row e) = ω e - ω ((sevenLabel k).anchor e))
    (hR : ∀ p, resTab R p = ω p - rowVal (valTab Q) (sevenExp p))
    (hMin : ∀ e x, (sevenLabel k).anchor x = x → x ≠ (sevenLabel k).anchor e →
      ∑ f, sevenM e f * sevenN k x f ≠ 0 →
        lexScan (resTab (b := b) R e) (resTab R x) b = true) :
    IsConsistent sevenA sevenB sevenZ ω (sevenLabel k) := by
  have hv : valTab Q = (sevenLabel k).values ω :=
    Label.values_unique (sevenLabel_isLabel k) ω hQ
  refine isConsistent_of_monomialCert (a := sevenA) (a' := sevenB) (z := sevenZ)
    (L := sevenLabel k) (sevenLabel_isLabel k) ω hω sevenExp sevenM
    (fun e f => seven_paramMatrix _ e f) (fun e => rfl) (sevenN k) 1
    one_ne_zero (seven_inv k) (resTab R) (fun p => hv ▸ hR p) (seven_root k)
    (fun e x hx hne hC => toLex_lt_of_lexScan (hMin e x hx hne hC))

end Counting.RankSeven
