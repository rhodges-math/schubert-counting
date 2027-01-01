module

public import SchubertCounting.Paper.CountingPerturbBoundRefine

/-! # The cost comparisons and consistency in the refined order

Impose the following finite set of strict linear comparisons on costs assigned to `p`.
(a) The least monomial of `Δ₀` and of every nonzero numerator remains strictly cheaper than
every other monomial of the same Laurent polynomial. (b) For `j ≠ j(e)` each nonzero numerator in
position `(e, j)` has its least cost strictly above that of `Δ₀`. (c) The costs of the monomials
`μ_e` satisfy (2.46). In the prescribed column `j(e)` the least exponent of the scaled numerator is
already the least exponent of `Δ₀`, by independence. This equality persists under every assignment
of costs.

`CostCompare ω L κ τ` states (a)–(c) for integer costs `κ` of `q` and `τ` of `t`. In (a) "the
least monomial" is the least monomial for the original values `W` (unique by independence); it
implies the form `CostComparisons` used for the lattice problem.

**The label is still consistent in the refined order** (`isConsistent_refineVal`): in the refined
order the least monomial of `Δ₀` and of every numerator is the one for `W`;
in column `j(e)` the least exponents differ by `α_e` (independence), so the
cost part of the value of `Ĝ_{e j(e)}` vanishes; in the other columns (b) makes it positive.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n b : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- `M(q)` over `ℂ` is the image of `M(q)` over `ℤ`. -/
theorem formalMatrix_eq_map :
    formalMatrix a a' z = (formalMatZ a a' z).map (MvPolynomial.map (Int.castRingHom ℂ)) := by
  rw [formalMatZ, paramMatrix_map]
  simp only [formalMatrix, Function.comp_def, map_X]

/-- `det M_J` over `ℂ` is the image of `Δ₀` over `ℤ`. -/
theorem anchorDet_eq_map (L : Label n (numParams a a' z)) :
    anchorDet a a' z L = MvPolynomial.map (Int.castRingHom ℂ) (anchorDetZ a a' z L) := by
  rw [anchorDetZ, RingHom.map_det, anchorDet, anchorMat, formalMatrix_eq_map]
  rfl

/-- The numerators over `ℂ` are the images of the numerators over `ℤ`. -/
theorem cramerNum_eq_map (L : Label n (numParams a a' z)) :
    cramerNum a a' z L = (cramerNumZ a a' z L).map (MvPolynomial.map (Int.castRingHom ℂ)) := by
  rw [cramerNumZ, cramerNum, Matrix.map_mul, anchorMat, formalMatrix_eq_map]
  congr 1
  exact (RingHom.map_adjugate (MvPolynomial.map (Int.castRingHom ℂ)) _).symm

/-- **The cost comparisons (a)–(c)** on integer costs `κ` (of `q`) and `τ` (of `t`): (a)
the least monomial for the values `W` of `Δ₀` and of every nonzero numerator remains strictly
cheaper than every other monomial; (b) for `j ≠ j(e)` every monomial of the scaled numerator at
`(e, j)` costs strictly more than the least monomial of `Δ₀`; (c) the costs of the `μ_e` satisfy
(2.46). -/
def CostCompare (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z))
    (κ : Fin (numParams a a' z) → ℤ) (τ : LowerPos n → ℤ) : Prop :=
  (∀ f ∈ insert (anchorDetZ a a' z L) (Set.range fun p : LowerPos n × AllowedPos z =>
      cramerNumZ a a' z L p.1 p.2),
    ∀ m₀, IsLeastMono a a' z (fun i => toLex (L.values ω i)) f m₀ →
      ∀ m ∈ f.support, m ≠ m₀ → monoWt a a' z κ m₀ < monoWt a a' z κ m) ∧
  (∀ e f, anchorRows z L f ≠ L.anchor e → ∀ m₀, IsLeastMono a a' z κ (anchorDetZ a a' z L) m₀ →
    ∀ m ∈ (cramerNumZ a a' z L e f).support,
      monoWt a a' z κ m₀ < monoWt a a' z κ m + τ (anchorRows z L f) - muWt a a' z L κ τ e) ∧
  IsStrictMongeWt (muWt a a' z L κ τ)

variable {a a' z}

/-- Refined monomial values: the cost, then the value. -/
theorem expVal_refine {d : ℕ} (W : Fin d → Fin b → ℚ) (κ : Fin d → ℤ) (m : Fin d →₀ ℕ) :
    expVal (fun i => Fin.cons (κ i : ℚ) (W i)) m =
      Fin.cons ((∑ i, m i • κ i : ℤ) : ℚ) (expVal W m) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [expVal, Finset.sum_apply]
  · simp [expVal, Finset.sum_apply]

end Counting
