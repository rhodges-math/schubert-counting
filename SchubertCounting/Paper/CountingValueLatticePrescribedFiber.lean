module

public import SchubertCounting.Paper.CountingResidueAnchorIndependence
public import SchubertCounting.Paper.CountingResidueLabelRealization
public import SchubertCounting.Paper.CountingResidueRecoverUnique

/-! # Valuation fibers before imposing the chart equations -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Submodule

variable {Γ k K ι J : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Module ℚ Γ] [Field k] [Field K] [Algebra k K]

/-- The value of a nonzero parameter-field multiple of a target entry lies in the
translate of the parameter span by the value of that entry. -/
theorem valued_parameter_multiple_coset [Fintype ι]
    (ν : AddValuation K (WithTop Γ)) (q : ι → K) (hq : ∀ i, q i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i)))
    {h g : K} (hh : h ∈ IntermediateField.adjoin k (Set.range q)) (hhn : h ≠ 0) (hg : g ≠ 0) :
    val0 ν (h * g) = val0 ν h + val0 ν g ∧
      val0 ν (h * g) ∈ (fun x => val0 ν g + x) ''
        (↑(span ℚ (Set.range fun i => val0 ν (q i))) : Set Γ) := by
  refine ⟨val0_mul ν hhn hg, val0 ν h, val0_mem_parameter_span ν q hq hConst hW hh hhn, ?_⟩
  rw [val0_mul ν hhn hg, add_comm]

/-- The value of an anchor combination equals the infimum of the summand values. -/
theorem valued_anchor_combination [Fintype ι] [Fintype J]
    (ν : AddValuation K (WithTop Γ))
    (q : ι → K) (g : J → K) (hq : ∀ i, q i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (Sum.elim (fun j => val0 ν (g j)) (fun i => val0 ν (q i))))
    (c : J → K) (hc : ∀ j, c j ∈ IntermediateField.adjoin k (Set.range q)) :
    ν (∑ j, c j * g j) = Finset.univ.inf (fun j => ν (c j) + ν (g j)) := by
  classical
  by_cases h : ∃ j, c j ≠ 0
  · obtain ⟨j, -, hj, hmin⟩ := valued_anchor_sum_minimum ν q g hq hg hConst hInd c hc h
    simp only [← ν.map_mul]
    rw [hj]
    apply le_antisymm
    · apply Finset.le_inf
      intro i _
      by_cases he : i = j
      · simp [he]
      · exact (hmin i he).le
    · exact Finset.inf_le (Finset.mem_univ j)
  · push Not at h
    simp [h]

variable {n d : ℕ} {z : Equiv.Perm (Fin n)}

/-- The tuples of nonzero parameters with the values specified by a label. -/
def PrescribedLabelFiber (ν : AddValuation K (WithTop Γ)) (L : Label n d)
    (g : LowerPos n → K) :=
  {q : Fin d → K // (∀ i, q i ≠ 0) ∧
    LabelCarriesValues L (fun e => val0 ν (g e)) (fun i => val0 ν (q i))}

/-- Anchor entries and parameters, ordered by their chart indices. -/
noncomputable def labelFiberCoordinates (z : Equiv.Perm (Fin n)) (L : Label n d)
    (g : LowerPos n → K) (q : Fin d → K) : AllowedPos z ⊕ Fin d → K :=
  Sum.elim (g ∘ anchorRows z L) q

/-- The valuation fiber of a label exists, and its anchors and parameters are independent.
Polynomial and rational evaluations have finite constant value across the fiber, and
every combination of anchors over the parameter field satisfies the minimum formula. -/
theorem prescribed_label_valuation_fiber [IsAlgClosed K]
    (ν : AddValuation K (WithTop Γ)) (L : Label n d) (hL : L.IsLabel z)
    (g : LowerPos n → K) (hg : ∀ e, g e ≠ 0)
    (hω : LinearIndependent ℚ (fun e => val0 ν (g e)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    let F := PrescribedLabelFiber ν L g
    let x (q : F) := labelFiberCoordinates z L g q.val
    Nonempty F ∧
      (∀ q : F, AlgebraicIndependent k (x q)) ∧
      (∀ (q r : F) (P : MvPolynomial (AllowedPos z ⊕ Fin d) k), P ≠ 0 →
        ν (aeval (x q) P) ≠ ⊤ ∧ ν (aeval (x q) P) = ν (aeval (x r) P)) ∧
      (∀ (q r : F) (P Q : MvPolynomial (AllowedPos z ⊕ Fin d) k), P ≠ 0 → Q ≠ 0 →
        ν (aeval (x q) P / aeval (x q) Q) ≠ ⊤ ∧
          ν (aeval (x q) P / aeval (x q) Q) = ν (aeval (x r) P / aeval (x r) Q)) ∧
      (∀ (q : F) (c : AllowedPos z → K),
        (∀ j, c j ∈ IntermediateField.adjoin k (Set.range q.val)) →
        ν (∑ j, c j * g (anchorRows z L j)) =
          Finset.univ.inf (fun j => ν (c j) + ν (g (anchorRows z L j)))) := by
  let F := PrescribedLabelFiber ν L g
  let x (q : F) := labelFiberCoordinates z L g q.val
  let ω (e : LowerPos n) := val0 ν (g e)
  have hx (q : F) : ∀ i, x q i ≠ 0 := by
    rintro (j | i)
    · exact hg (anchorRows z L j)
    · exact q.property.1 i
  have hW (q : F) :
    LinearIndependent ℚ (Label.anchorParamValues z L ω (fun i => val0 ν (q.val i))) :=
    Label.anchorParamValues_independent hL ω _ hω q.property.2
  have hValues (q : F) : (fun i => val0 ν (x q i)) =
      Label.anchorParamValues z L ω (fun i => val0 ν (q.val i)) := by
    funext i
    cases i <;> rfl
  have hAI (q : F) : AlgebraicIndependent k (x q) :=
    algebraicIndependent_of_indep_values ν (x q) (hx q) hConst (hValues q ▸ hW q)
  have hEval (q : F) {P : MvPolynomial (AllowedPos z ⊕ Fin d) k} (hP : P ≠ 0) :
      aeval (x q) P ≠ 0 := fun he => hP ((algebraicIndependent_iff.mp (hAI q)) P he)
  have hSame (q r : F) (P : MvPolynomial (AllowedPos z ⊕ Fin d) k) :
      ν (aeval (x q) P) = ν (aeval (x r) P) := by
    have hParams := label_values_eq_of_carries hL ω _ _ r.property.2 q.property.2
    apply aeval_values_eq_of_generator_values_eq ν (x q) (x r) (hx q) (hx r) hConst
      (hValues q ▸ hW q)
    intro i
    rw [congrFun (hValues r) i, congrFun (hValues q) i, hParams]
  obtain ⟨q₀, hq₀, hCarry⟩ := exists_label_scaling_tuple ν L hL g hg
  refine ⟨⟨⟨q₀, hq₀, hCarry⟩⟩, hAI, ?_, ?_, ?_⟩
  · intro q r P hP
    exact ⟨ν.ne_top_iff.mpr (hEval q hP), hSame q r P⟩
  · intro q r P Q hP hQ
    refine ⟨ν.ne_top_iff.mpr (div_ne_zero (hEval q hP) (hEval q hQ)), ?_⟩
    rw [ν.map_div, ν.map_div, hSame q r P, hSame q r Q]
  · intro q c hc
    exact valued_anchor_combination ν q.val (g ∘ anchorRows z L) q.property.1
      (fun j => hg (anchorRows z L j)) hConst (hW q) c hc

end Counting
