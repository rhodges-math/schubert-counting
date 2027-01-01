module

public import SchubertCounting.Paper.CountingFormulaLiftData
public import SchubertCounting.Paper.CountingResidueChartEquations
public import SchubertCounting.Paper.CountingResidueScaling

/-! # The normalized square system of a label over any valued field -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA IsLocalRing MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K Γ : Type*} [Field k] [Field K]
  [Algebra k K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

local notation "σ" => Fin (numParams a a' z)

/-- The row ratio left after normalizing the evaluated Cramer equations. -/
noncomputable def labelCramerRatio (k : Type*) [Field k] [Algebra k K]
    (L : Label n (numParams a a' z)) (T : Matrix (Fin n) (Fin n) K) (r : σ → K)
    (p : LowerPos n) (j : AllowedPos z) : K :=
  (T (anchorRows z L j).row (anchorRows z L j).col / T p.row p.col) *
    (aeval r (cramerNumOver a a' z k L p j) / aeval r (anchorDetOver a a' z k L))

private theorem scaled_row_zero_iff {ι : Type*} [Fintype ι]
    (D r t : K) (N g : ι → K) (hr : r ≠ 0) (ht : t ≠ 0) :
    (D - ∑ j, (g j / t) * N j) / r = 0 ↔ D * t = ∑ j, N j * g j := by
  have hMul : (∑ j, (g j / t) * N j) * t = ∑ j, N j * g j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht, mul_comm]
  simp only [div_eq_zero_iff, hr, or_false, sub_eq_zero]
  exact ⟨fun h => (congrArg (· * t) h).trans hMul,
    fun h => mul_right_cancel₀ ht (h.trans hMul.symm)⟩

/-- When exactly the distinguished Cramer ratio has value zero, the normalized nonanchor
equations reduce to binomials and cut out the prescribed valuation fiber on the torus. -/
theorem exists_normalized_label_system
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ r c, r < c → T r c = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (hD : anchorDetOver a a' z k L ≠ 0)
    (hN : ∀ i : σ, let p := L.nonAnchorAt hL.card_nonAnchor i
      cramerNumOver a a' z k L p (labelCol hL p) ≠ 0)
    (hUnit : ∀ i : σ, let p := L.nonAnchorAt hL.card_nonAnchor i
      ν (labelCramerRatio k L T r p (labelCol hL p)) = 0)
    (hSmall : ∀ (i : σ) (j : AllowedPos z), let p := L.nonAnchorAt hL.card_nonAnchor i
      j ≠ labelCol hL p → 0 < ν (labelCramerRatio k L T r p j)) :
    let O := ν.toValuation.valuationSubring
    ∃ (E : σ → MvPolynomial σ O) (d m : σ → σ →₀ ℕ) (u : σ → (ResidueField O)ˣ),
      (∀ i, (E i).map (residue O) = monomial (d i) 1 - monomial (m i) (u i : ResidueField O)) ∧
      (∀ i, let p := L.nonAnchorAt hL.card_nonAnchor i
        let D := anchorDetOver a a' z k L
        let P := cramerNumOver a a' z k L p (labelCol hL p)
        d i ∈ D.support ∧ m i ∈ P.support ∧
          (∀ j ∈ D.support, j ≠ d i →
            ν (residueScaledCoeff r D (d i)) < ν (residueScaledCoeff r D j)) ∧
          (∀ j ∈ P.support, j ≠ m i →
            ν (residueScaledCoeff r P (m i)) < ν (residueScaledCoeff r P j))) ∧
      (∀ (i : σ) (x : σ → K),
        let p := L.nonAnchorAt hL.card_nonAnchor i
        let D := anchorDetOver a a' z k L
        let q j := r j * x j
        aeval x (E i) = (aeval q D - ∑ j : AllowedPos z,
          (T (anchorRows z L j).row (anchorRows z L j).col / T p.row p.col) *
            aeval q (cramerNumOver a a' z k L p j)) / aeval r D) ∧
      (∀ x : σ → Oˣ,
        let q : σ → K := fun j => r j * (↑(x j) : O)
        aeval q (anchorDetOver a a' z k L) ≠ 0 ∧
          (ChartSolution a a' z T q ↔ ∀ i, eval (fun j => (x j : O)) (E i) = 0)) := by
  classical
  let O := ν.toValuation.valuationSubring
  let D := anchorDetOver a a' z k L
  let p := L.nonAnchorAt hL.card_nonAnchor
  let N (i : σ) := cramerNumOver a a' z k L (p i)
  let c (i : σ) (j : AllowedPos z) :=
    T (anchorRows z L j).row (anchorRows z L j).col / T (p i).row (p i).col
  have hRat (i : σ) (j : AllowedPos z) : c i j * aeval r (N i j) / aeval r D =
      labelCramerRatio k L T r (p i) j := by
    rw [labelCramerRatio, ← mul_div_assoc]
  have hForm (i : σ) := exists_normalized_cramer_equation ν r hr hConst hW D hD (N i)
    (c i) (labelCol hL (p i)) (hN i)
    (fun j => by
      rw [hRat]
      by_cases hj : j = labelCol hL (p i)
      · have hu : ν (labelCramerRatio k L T r (p i) (labelCol hL (p i))) = 0 := hUnit i
        rw [hj, hu]
      · exact (hSmall i j hj).le)
    (by rw [hRat]; exact hUnit i)
    (fun j hj => by rw [hRat]; exact hSmall i j hj)
  choose d hd m hm hDmin hNmin u E hEval hRed using hForm
  refine ⟨E, d, m, u, hRed, fun i => ⟨hd i, hm i, hDmin i, hNmin i⟩, hEval, ?_⟩
  intro x
  let xK (i : σ) : K := (x i : O)
  let q (i : σ) := r i * xK i
  have hxK (i : σ) : xK i ≠ 0 := fun h => (x i).ne_zero (Subtype.ext h)
  have hq (i : σ) : q i ≠ 0 := mul_ne_zero (hr i) (hxK i)
  have hEvalMap (P : MvPolynomial σ O) :
      (algebraMap O K) (eval (fun j => (x j : O)) P) = aeval xK P :=
    MvPolynomial.eval₂_comp _ _ _
  obtain ⟨m₀, -, hD₀, -, Q, hQEval, hQRed⟩ := exists_residueNormalized ν r hr hConst hW D hD
  have hDq : aeval q D ≠ 0 := by
    intro h
    have hQ := (hEvalMap Q).trans (hQEval xK)
    change _ = aeval q D / aeval r D at hQ
    have hQUnit := eval_isUnit_of_monomial_reduction Q m₀ hQRed x
    exact (hQUnit.map (algebraMap O K)).ne_zero (hQ.trans (by simp [h]))
  have hAt (i : σ) : p i ∉ Set.range (anchorRows z L) := by
    rintro ⟨j, hj⟩
    exact L.anchor_nonAnchorAt_ne hL.card_nonAnchor i
      ((congrArg L.anchor hj).symm.trans ((anchor_anchorRows hL.card_anchor j).trans hj))
  have hAll (e : LowerPos n) (he : e ∉ Set.range (anchorRows z L)) : ∃ i, p i = e := by
    apply L.exists_nonAnchorAt hL.card_nonAnchor
    intro h
    exact he ⟨labelCol hL e, (anchorRows_labelCol hL e).trans h⟩
  have hEq (i : σ) : eval (fun j => (x j : O)) (E i) = 0 ↔
      aeval q D * T (p i).row (p i).col =
        ∑ j, aeval q (N i j) * T (anchorRows z L j).row (anchorRows z L j).col := by
    have hInj : Function.Injective (algebraMap O K) := Subtype.val_injective
    rw [← hInj.eq_iff, map_zero, hEvalMap, hEval i xK]
    exact scaled_row_zero_iff _ _ _
      (fun j => aeval q (N i j)) (fun j => T (anchorRows z L j).row (anchorRows z L j).col)
      hD₀ (hTn (p i))
  refine ⟨hDq, ?_⟩
  change ChartSolution a a' z T q ↔ _
  rw [chartSolution_iff_cramerOver hz hz' hT (fun i => hTn (LowerPos.mk i i le_rfl)) L hq hDq]
  exact ⟨fun h i => (hEq i).mpr (h (p i) (hAt i)), fun h e he => by
    obtain ⟨i, rfl⟩ := hAll e he
    exact (hEq i).mp (h i)⟩

end Counting
