module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import SchubertCounting.Paper.CountingResidueLabelExponent

/-! # Independent anchor values and the anchor minor -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial Submodule

variable {Γ k K ι J : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  [Field k] [Field K] [Algebra k K]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- Two sums of anchor values and parameter-span elements can be equal only when they
use the same anchor. -/
theorem anchors_eq_of_value_cosets {ω : J → Γ} {W : ι → Γ}
    (hInd : LinearIndependent ℚ (Sum.elim ω W)) {i j : J} {x y : Γ}
    (hx : x ∈ span ℚ (Set.range W)) (hy : y ∈ span ℚ (Set.range W))
    (h : ω i + x = ω j + y) : i = j := by
  obtain ⟨hω, -, hDisj⟩ := linearIndependent_sum.mp hInd
  have hEq : ω i - ω j = y - x := by
    calc
      ω i - ω j = (ω i + x) - ω j - x := by abel
      _ = y - x := by rw [h]; abel
  apply hω.injective
  refine sub_eq_zero.mp (Submodule.disjoint_def.mp hDisj _ ?_ ?_)
  · exact Submodule.sub_mem _ (subset_span (Set.mem_range_self i))
      (subset_span (Set.mem_range_self j))
  · change ω i - ω j ∈ span ℚ (Set.range W)
    rw [hEq]
    exact Submodule.sub_mem _ hy hx

variable [Fintype ι]

/-- A nonzero rational function of the chart coordinates has value in the span of
their values. -/
theorem val0_mem_parameter_span
    (ν : AddValuation K (WithTop Γ)) (q : ι → K) (hq : ∀ j, q j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun j => val0 ν (q j)))
    {x : K} (hx : x ∈ IntermediateField.adjoin k (Set.range q)) (hn : x ≠ 0) :
    val0 ν x ∈ span ℚ (Set.range fun j => val0 ν (q j)) := by
  let F := IntermediateField.adjoin k (Set.range q)
  let S := span ℚ (Set.range fun j => val0 ν (q j))
  have hl := (mem_fieldValueLattice ν (AddMonoidHom.id Γ) F (val0 ν x)).mpr ⟨x, hx, hn, rfl⟩
  rw [fieldValueLattice_adjoin ν (AddMonoidHom.id Γ) hConst hq hW] at hl
  exact (AddSubgroup.closure_le S.toAddSubgroup).mpr subset_span hl

variable [Fintype J]

/-- A nonzero combination of distinct anchors over the parameter field has one
strictly least summand. -/
theorem valued_anchor_sum_min_of_distinct_cosets (ν : AddValuation K (WithTop Γ))
    (q : ι → K) (g : J → K) (hq : ∀ i, q i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i)))
    (hCosets : ∀ i j,
      val0 ν (g i) - val0 ν (g j) ∈ span ℚ (Set.range fun i => val0 ν (q i)) → i = j)
    (c : J → K) (hc : ∀ j, c j ∈ IntermediateField.adjoin k (Set.range q))
    (hNonzero : ∃ j, c j ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ν (∑ i, c i * g i) = ν (c j * g j) ∧
      ∀ i, i ≠ j → ν (c j * g j) < ν (c i * g i) := by
  classical
  let s := Finset.univ.filter fun j => c j ≠ 0
  let f (j : J) := c j * g j
  have hs (i : J) : i ∈ s ↔ c i ≠ 0 := by simp [s]
  have hf (i : J) (hi : i ∈ s) : f i ≠ 0 := mul_ne_zero ((hs i).mp hi) (hg i)
  have hInjective (i j : J) (hi : i ∈ s) (hj : j ∈ s) (he : ν (f i) = ν (f j)) : i = j := by
    rw [← coe_val0 ν (hf i hi), ← coe_val0 ν (hf j hj), WithTop.coe_inj,
      show f i = c i * g i from rfl, show f j = c j * g j from rfl,
      val0_mul ν ((hs i).mp hi) (hg i), val0_mul ν ((hs j).mp hj) (hg j)] at he
    apply hCosets i j
    have hDiff : val0 ν (g i) - val0 ν (g j) = val0 ν (c j) - val0 ν (c i) := by
      calc
        val0 ν (g i) - val0 ν (g j) =
            (val0 ν (c i) + val0 ν (g i)) - val0 ν (g j) - val0 ν (c i) := by abel
        _ = _ := by rw [he]; abel
    rw [hDiff]
    exact Submodule.sub_mem _ (val0_mem_parameter_span ν q hq hConst hW (hc j) ((hs j).mp hj))
      (val0_mem_parameter_span ν q hq hConst hW (hc i) ((hs i).mp hi))
  have hS : s.Nonempty := hNonzero.imp fun j hj => (hs j).mpr hj
  obtain ⟨j, hj, hjMin⟩ := Finset.exists_mem_eq_inf' hS (fun i => ν (f i))
  have hjLt (i : J) (hi : i ≠ j) : ν (f j) < ν (f i) := by
    by_cases his : i ∈ s
    · exact lt_of_le_of_ne (hjMin.symm.trans_le (Finset.inf'_le _ his))
        (fun he => hi (hInjective i j his hj he.symm))
    · have hci : c i = 0 := not_ne_iff.mp (fun h => his ((hs i).mpr h))
      change ν (f j) < ν (c i * g i)
      rw [hci, zero_mul, ν.map_zero]
      exact lt_top_iff_ne_top.mpr (ν.ne_top_iff.mpr (hf j hj))
  refine ⟨j, (hs j).mp hj, ?_, hjLt⟩
  change ν (∑ i, f i) = ν (f j)
  have hSum : ∑ i ∈ s, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    simp only [f, not_ne_iff.mp (fun h => hi ((hs i).mpr h)), zero_mul]
  rw [← hSum]
  exact ν.toValuation.map_sum_eq_of_lt hj fun i hi =>
    hjLt i (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h))

/-- Anchors whose values are rationally independent together with the parameter values
have distinct cosets modulo the parameter span. -/
theorem valued_anchor_sum_minimum (ν : AddValuation K (WithTop Γ))
    (q : ι → K) (g : J → K) (hq : ∀ i, q i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (Sum.elim (fun j => val0 ν (g j)) (fun i => val0 ν (q i))))
    (c : J → K) (hc : ∀ j, c j ∈ IntermediateField.adjoin k (Set.range q))
    (hNonzero : ∃ j, c j ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ν (∑ i, c i * g i) = ν (c j * g j) ∧
      ∀ i, i ≠ j → ν (c j * g j) < ν (c i * g i) := by
  have hW : LinearIndependent ℚ (fun i => val0 ν (q i)) := hInd.comp Sum.inr Sum.inr_injective
  refine valued_anchor_sum_min_of_distinct_cosets ν q g hq hg hConst hW ?_ c hc hNonzero
  intro i j h
  exact anchors_eq_of_value_cosets hInd (Submodule.zero_mem _) h (by abel)

/-- Distinct parameter-value cosets give linear independence of
the anchors over the rational parameter field. -/
theorem anchor_independent_of_distinct_cosets (ν : AddValuation K (WithTop Γ))
    (q : ι → K) (g : J → K) (hq : ∀ i, q i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (q i)))
    (hCosets : ∀ i j,
      val0 ν (g i) - val0 ν (g j) ∈ span ℚ (Set.range fun i => val0 ν (q i)) → i = j) :
    LinearIndependent (IntermediateField.adjoin k (Set.range q)) g := by
  classical
  let F := IntermediateField.adjoin k (Set.range q)
  apply Fintype.linearIndependent_iff.mpr
  intro c h0 j
  by_contra hn
  let cK (i : J) : K := algebraMap F K (c i)
  have hne : cK j ≠ 0 := fun h => hn ((map_eq_zero_iff _ (algebraMap F K).injective).mp h)
  obtain ⟨l, hl, he, -⟩ :=
    valued_anchor_sum_min_of_distinct_cosets ν q g hq hg hConst hW hCosets cK
    (fun i => (c i : F).property) ⟨j, hne⟩
  have e : ∑ i, cK i * g i = 0 := by
    simpa only [cK, Algebra.smul_def] using h0
  rw [e, ν.map_zero] at he
  exact (ν.ne_top_iff.mpr (mul_ne_zero hl (hg l))) he.symm

/-- Independence of the anchor and parameter values gives linear independence of
the anchors over the rational parameter field. -/
theorem anchor_linearIndependent_parameterField (ν : AddValuation K (WithTop Γ))
    (q : ι → K) (g : J → K) (hq : ∀ i, q i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (Sum.elim (fun j => val0 ν (g j)) (fun i => val0 ν (q i)))) :
    LinearIndependent (IntermediateField.adjoin k (Set.range q)) g := by
  classical
  let F := IntermediateField.adjoin k (Set.range q)
  apply Fintype.linearIndependent_iff.mpr
  intro c h0 j
  by_contra hn
  let cK (i : J) : K := algebraMap F K (c i)
  have hne : cK j ≠ 0 := fun h => hn ((map_eq_zero_iff _ (algebraMap F K).injective).mp h)
  obtain ⟨l, hl, he, -⟩ := valued_anchor_sum_minimum ν q g hq hg hConst hInd cK
    (fun i => (c i : F).property) ⟨j, hne⟩
  have e : ∑ i, cK i * g i = 0 := by
    simpa only [cK, Algebra.smul_def] using h0
  rw [e, ν.map_zero] at he
  exact (ν.ne_top_iff.mpr (mul_ne_zero hl (hg l))) he.symm

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
local notation "σ" => Fin (numParams a a' z)

/-- On a chart solution, independent anchor and parameter values force
the inferred anchor submatrix to be invertible. -/
theorem anchor_det_ne_of_chart_solution (ν : AddValuation K (WithTop Γ))
    (L : Label n (numParams a a' z))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ r c, r < c → T r c = 0)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (q : σ → K) (hq : ChartSolution a a' z T q)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hInd : LinearIndependent ℚ (Sum.elim
      (fun j : AllowedPos z => val0 ν (T (anchorRows z L j).row (anchorRows z L j).col))
      (fun i => val0 ν (q i)))) :
    aeval q (anchorDetOver a a' z k L) ≠ 0 := by
  classical
  let F := IntermediateField.adjoin k (Set.range q)
  let Q (i : σ) : F := ⟨q i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  let J := anchorRows z L
  let B := (paramMatrix a a' z Q).submatrix J id
  let g (j : AllowedPos z) := T (J j).row (J j).col
  have hind : LinearIndependent F g :=
    anchor_linearIndependent_parameterField ν q g hq.1 (fun j => hTn (J j)) hConst hInd
  have hMap : B.map (algebraMap F K) = (paramMatrix a a' z q).submatrix J id := by
    change ((paramMatrix a a' z Q).map (algebraMap F K)).submatrix J id = _
    rw [paramMatrix_map]
    rfl
  have hD : aeval q (anchorDetOver a a' z k L) = algebraMap F K B.det := by
    rw [aeval_anchorDetOver, ← hMap, RingHom.map_det]
    rfl
  obtain ⟨-, s, hs⟩ := (chartSolution_iff hz hz' hT (fun i => hTn (LowerPos.mk i i le_rfl))).mp hq
  have hg : g = B.map (algebraMap F K) *ᵥ s := by
    rw [hMap]
    funext j
    exact hs (J j)
  intro h
  have hB := (map_eq_zero_iff _ (algebraMap F K).injective).mp (hD.symm.trans h)
  obtain ⟨u, hun, hu⟩ := B.exists_vecMul_eq_zero_iff.mpr hB
  have hKernel : ((algebraMap F K) ∘ u) ᵥ* B.map (algebraMap F K) = 0 := by
    ext i
    rw [← RingHom.map_vecMul, hu, Pi.zero_apply, map_zero]
    rfl
  have hZero : ∑ i, u i • g i = 0 := by
    change ((algebraMap F K) ∘ u) ⬝ᵥ g = 0
    rw [hg, dotProduct_mulVec, hKernel, zero_dotProduct]
  exact hun (funext fun j => Fintype.linearIndependent_iff.mp hind u hZero j)

end Counting
