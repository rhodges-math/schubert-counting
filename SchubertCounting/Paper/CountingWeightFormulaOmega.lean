module

public import SchubertCounting.Paper.CountingWeightFormulaGeneric
public import SchubertCounting.Paper.CountingWeightFormulaOmegaExtension
public import SchubertCounting.Paper.CountingWeightFormulaOmegaLabels

/-! # Theorem 1.5 for the valuation `ν_ω`

The setting of §1 and §2.5: `𝕜(g)` is the field of rational functions in the lower triangular
entries `g_p` over `𝕜`, `ν_ω` is the valuation on `𝕜(g)` trivial on `𝕜` with `ν_ω(g_p) = ω_p`
in `ℚ^N`, ordered lexicographically (`chartOmegaValuation`), and `ν_ω` is extended to the
algebraic closure `GenericChartField` of `𝕜(g)` as after Lemma 2.33: the value of
`h ≠ 0` is `ν_ω(f)/m` when `h^m` and `f ∈ 𝕜(g)^×` have the same value.

* `exists_chartOmegaValuation_extension`: the extension of `ν_ω`.
* `schubert_weight_formula_omega`: **Theorem 1.5** with (1.6) for this extension: the label
  sum, the solutions carrying each consistent label, `e_L = |det 𝓔|` and `f_L = 1`.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial GaussSeries Spec

variable (n : ℕ) (k : Type) [Field k] {b : ℕ}

local notation "P" => MvPolynomial (LowerPos n) k
local notation "F" => FractionRing (MvPolynomial (LowerPos n) k)
local notation "CField" => GenericChartField n k

/-- **The valuation `ν_ω` on `𝕜(g)`**: trivial on `𝕜`, with `ν_ω(g_p) = ω_p` in `ℚ^N` ordered
lexicographically. The value of a nonzero polynomial is that of its lowest term. -/
noncomputable abbrev chartOmegaValuation (ω : LowerPos n → Fin b → ℚ) :
    AddValuation F (WithTop (Lex (Fin b → ℚ))) :=
  lexGauss (K := k) ω

/-- `ν_ω(g_p) = ω_p`. -/
theorem chartOmegaValuation_X (ω : LowerPos n → Fin b → ℚ) (e : LowerPos n) :
    chartOmegaValuation n k ω (algebraMap P F (X e)) = ↑(toLex (ω e)) := by
  rw [chartOmegaValuation, lexGauss, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply,
    weightedGaussVal_X]
  rfl

/-- `ν_ω` is trivial on `𝕜`. -/
theorem chartOmegaValuation_C (ω : LowerPos n → Fin b → ℚ) {c : k} (hc : c ≠ 0) :
    chartOmegaValuation n k ω (algebraMap P F (C c)) = 0 := by
  rw [chartOmegaValuation, lexGauss, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply,
    weightedGaussVal_C, trivialValuation_of_ne _ hc]

private theorem genericChartTarget_eq (e : LowerPos n) :
    genericChartTarget n k e.row e.col = algebraMap F CField (algebraMap P F (X e)) := by
  rw [genericChartTarget, dite_eq_left e.col_le_row]
  rfl

/-- **The extension of `ν_ω` to the algebraic closure of `𝕜(g)`** (Lemma 2.33 and the
identification after it). There is a valuation `ν` on the algebraic closure of `𝕜(g)` with
values in `ℚ^N` whose restriction to `𝕜(g)` is `ν_ω`; it is trivial on `𝕜`, `ν(g_p) = ω_p`,
and the value of each `h ≠ 0` is `ν_ω(f)/m` for some `m > 0` and `f ∈ 𝕜(g)^×`. -/
theorem exists_chartOmegaValuation_extension (ω : LowerPos n → Fin b → ℚ) :
    ∃ ν : AddValuation CField (WithTop (Lex (Fin b → ℚ))),
      (∀ f : F, ν (algebraMap F CField f) = chartOmegaValuation n k ω f) ∧
      (∀ c : k, c ≠ 0 → ν (algebraMap k CField c) = 0) ∧
      (∀ e : LowerPos n, ν (genericChartTarget n k e.row e.col) = ↑(toLex (ω e))) ∧
      ∀ x : CField, x ≠ 0 → ∃ (m : ℕ) (f : F), 0 < m ∧ f ≠ 0 ∧
        m • val0 ν x = val0 (chartOmegaValuation n k ω) f := by
  obtain ⟨ν, hbase, hdiv⟩ := exists_divisible_addVal_extension F (E := CField)
    (chartOmegaValuation n k ω)
  refine ⟨ν, hbase, fun c hc => ?_, fun e => ?_, hdiv⟩
  · rw [IsScalarTower.algebraMap_apply k F CField, IsScalarTower.algebraMap_apply k P F,
      MvPolynomial.algebraMap_eq, hbase, chartOmegaValuation_C n k ω hc]
  · rw [genericChartTarget_eq, hbase, chartOmegaValuation_X]

variable {n k}

/-- **Theorem 1.5 and (1.6) for `ν_ω`.** Let `(u, v; w)` be balanced with `u ≤ w` and `v ≤ w`,
and `ω` a basis of `ℚ^N` satisfying the strict Monge inequalities, over an algebraically closed
field `𝕜`. Let `ν` be a valuation on the algebraic closure of `𝕜(g)` with values in `ℚ^N`,
trivial on `𝕜` with `ν(g_p) = ω_p`, such as an extension of `ν_ω`. Then
`c^w_{u,v} = ∑_L e_L f_L = ∑_L |det 𝓔|` over the consistent labels `Lab_ω(w)`; each solution
carries exactly one consistent label, exactly `|det 𝓔|` solutions carry `L`, and the
ramification index and residue degree of `𝕜(g) ⊆ 𝕜(g, q)` for `ν` are `e_L = |det 𝓔|` and
`f_L = 1`. -/
theorem schubert_weight_formula_omega_of [IsAlgClosed k] (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (ν : AddValuation CField (WithTop (Lex (Fin b → ℚ))))
    (hc : ∀ c : k, c ≠ 0 → ν (algebraMap k CField c) = 0)
    (hT : ∀ e : LowerPos n, ν (genericChartTarget n k e.row e.col) = ↑(toLex (ω e))) :
    ChartWeightFormula (k := k) u v w ν (genericChartTarget n k)
      (consistentLabels (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω) := by
  let T := genericChartTarget n k
  have hTn := genericChartTarget_nonzero n k
  have hval (e : LowerPos n) : val0 ν (T e.row e.col) = toLex (ω e) := by
    rw [val0, hT e, WithTop.untopD_coe]
  have hI : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)) := by
    have h := hω.map' (toLexLinearEquiv ℚ (Fin b → ℚ)).toLinearMap
      (LinearEquiv.ker (toLexLinearEquiv ℚ (Fin b → ℚ)))
    convert h using 1
    funext e
    exact hval e
  have hM : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)) := by
    intro i k' j l hjl hli hik
    simp only [hval]
    exact hm i j k' l hjl hli hik
  let _ : Algebra.IsAlgebraic (chartTargetField (k := k) T) CField :=
    genericChartField_isAlgebraic
  have hF := schubert_weight_formula_all_fields u v w ν hbal hu hv T
    (genericChartTarget_isLowerTri n k) hTn hI hM hc
  rwa [valuationConsistentLabels_lex u v w hbal hu hv ν T hTn hc ω hω hm hT] at hF

/-- **Theorem 1.5 and (1.6) for `ν_ω`.** Let `(u, v; w)` be balanced with `u ≤ w` and `v ≤ w`,
and `ω` a basis of `ℚ^N` satisfying the strict Monge inequalities, over an algebraically closed
field `𝕜`. The valuation `ν_ω` of `𝕜(g)` extends to a valuation `ν` of its algebraic closure
with values in `ℚ^N` (each value `ν_ω(f)/m`), trivial on `𝕜` with `ν(g_p) = ω_p`, and for it
`c^w_{u,v} = ∑_L e_L f_L = ∑_L |det 𝓔|` over the consistent labels `Lab_ω(w)`; exactly
`|det 𝓔|` solutions carry `L`, and `e_L = |det 𝓔|` and `f_L = 1` are the ramification index
and residue degree of `𝕜(g) ⊆ 𝕜(g, q)` for `ν`. -/
theorem schubert_weight_formula_omega [IsAlgClosed k] (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω) :
    ∃ ν : AddValuation CField (WithTop (Lex (Fin b → ℚ))),
      (∀ f : F, ν (algebraMap F CField f) = chartOmegaValuation n k ω f) ∧
      (∀ c : k, c ≠ 0 → ν (algebraMap k CField c) = 0) ∧
      (∀ e : LowerPos n, ν (genericChartTarget n k e.row e.col) = ↑(toLex (ω e))) ∧
      (∀ x : CField, x ≠ 0 → ∃ (m : ℕ) (f : F), 0 < m ∧ f ≠ 0 ∧
        m • val0 ν x = val0 (chartOmegaValuation n k ω) f) ∧
      ChartWeightFormula (k := k) u v w ν (genericChartTarget n k)
        (consistentLabels (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω) := by
  obtain ⟨ν, hbase, hc, hT, hdiv⟩ := exists_chartOmegaValuation_extension n k ω
  exact ⟨ν, hbase, hc, hT, hdiv,
    schubert_weight_formula_omega_of u v w hbal hu hv ω hω hm ν hc hT⟩

end Counting
