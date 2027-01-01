module

public import SchubertCounting.Paper.CountingGaussTransferRigidity
public import Mathlib.Tactic.Ring

/-!
# Finite Gauss minima along a varying cost

The order of a polynomial is the minimum over its terms. For a fixed choice of
minimizing terms in a family of quotients, the possible costs form a closed
interval and the orders are affine there. The finitely many choices provide the
cover used in the auxiliary-cost rigidity argument.
-/

@[expose] public section

namespace Counting

open Set

/-- The value of one term as a function of an auxiliary cost. -/
structure GaussCostTerm where
  /-- The value contributed by the fixed costs. -/
  intercept : ℝ
  /-- The rational coefficient of the varying cost. -/
  slope : ℚ

namespace GaussCostTerm

/-- The affine value of a term at the given cost. -/
noncomputable def eval (a : GaussCostTerm) (h : ℝ) : ℝ := a.slope • h + a.intercept

/-- The value of a term varies continuously with the cost. -/
theorem continuous_eval (a : GaussCostTerm) : Continuous a.eval := by
  change Continuous (fun h : ℝ => a.slope • h + a.intercept)
  simp only [Rat.smul_def]
  exact (continuous_id.const_mul (a.slope : ℝ)).add_const a.intercept

private theorem orderConnected_le (a b : GaussCostTerm) :
    OrdConnected {h | a.eval h ≤ b.eval h} := by
  constructor
  intro x hx y hy h hh
  change a.eval x ≤ b.eval x at hx
  change a.eval y ≤ b.eval y at hy
  change a.eval h ≤ b.eval h
  simp only [eval, Rat.smul_def] at hx hy ⊢
  by_cases hs : (a.slope : ℝ) ≤ (b.slope : ℝ)
  · have hm := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hh.1)
    nlinarith
  · have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hh.2)
    nlinarith

variable {α : Type*} [Fintype α] [Nonempty α] (t : α → GaussCostTerm)

/-- The minimum of the values of a nonempty finite list of terms. -/
noncomputable def minValue (h : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (t i).eval h)

/-- The minimum value is attained by one of the terms. -/
theorem exists_minValue_eq (h : ℝ) : ∃ i, minValue t h = (t i).eval h := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : α => (t i).eval h)
  exact ⟨i, hi⟩

/-- A lower bound for every term is a lower bound for their minimum. -/
theorem le_minValue_iff {h v : ℝ} : v ≤ minValue t h ↔ ∀ i, v ≤ (t i).eval h := by
  simp [minValue, Finset.le_inf'_iff]

/-- The minimum is at most each of the term values. -/
theorem minValue_le (h : ℝ) (i : α) : minValue t h ≤ (t i).eval h :=
  (le_minValue_iff t).mp le_rfl i

/-- A term no greater than all other terms attains the minimum. -/
theorem minValue_eq {h : ℝ} {i : α} (hi : ∀ j, (t i).eval h ≤ (t j).eval h) :
    minValue t h = (t i).eval h :=
  le_antisymm (minValue_le t h i) ((le_minValue_iff t).mpr hi)

end GaussCostTerm

open GaussCostTerm

section Ratios

variable {ι δ : Type*} {τ : ι → Type*}
  [Fintype ι] [Fintype δ] [Nonempty δ] [∀ i, Fintype (τ i)] [∀ i, Nonempty (τ i)]
  (num : (i : ι) → τ i → GaussCostTerm) (den : δ → GaussCostTerm)

/-- The quotient values computed as differences of finite term minima. -/
noncomputable def gaussRatioValues (h : ℝ) (i : ι) : ℝ :=
  minValue (num i) h - minValue den h

private noncomputable def ratioPiece
    (I : Set ℝ) (hc : IsClosed I) (ho : OrdConnected I) (a : (∀ i, τ i) × δ) :
    GaussValuePiece ι where
  domain := {h ∈ I | (∀ i j, (num i (a.1 i)).eval h ≤ (num i j).eval h) ∧
      ∀ j, (den a.2).eval h ≤ (den j).eval h}
  closed := by
    show IsClosed (I ∩ {h | _})
    apply hc.inter
    have hN : IsClosed (⋂ i, ⋂ j, {h : ℝ | (num i (a.1 i)).eval h ≤ (num i j).eval h}) :=
      isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (num i (a.1 i)).continuous_eval (num i j).continuous_eval
    have hD : IsClosed (⋂ j, {h : ℝ | (den a.2).eval h ≤ (den j).eval h}) :=
      isClosed_iInter fun j => isClosed_le (den a.2).continuous_eval (den j).continuous_eval
    let A : Set ℝ := {h | (∀ i j, (num i (a.1 i)).eval h ≤ (num i j).eval h) ∧
      ∀ j, (den a.2).eval h ≤ (den j).eval h}
    have hEq : A =
        (⋂ i, ⋂ j, {h | (num i (a.1 i)).eval h ≤ (num i j).eval h}) ∩
          ⋂ j, {h | (den a.2).eval h ≤ (den j).eval h} := by
      ext h
      simp [A]
    change IsClosed A
    rw [hEq]
    exact hN.inter hD
  interval := by
    constructor
    intro x hx y hy h hh
    exact ⟨ho.out hx.1 hy.1 hh, fun i j =>
      (orderConnected_le (num i (a.1 i)) (num i j)).out (hx.2.1 i j) (hy.2.1 i j) hh,
      fun j => (orderConnected_le (den a.2) (den j)).out (hx.2.2 j) (hy.2.2 j) hh⟩
  slope i := (num i (a.1 i)).slope - (den a.2).slope
  intercept i := (num i (a.1 i)).intercept - (den a.2).intercept

/-- Gauss quotient values on a closed interval are fixed by one independent admissible
value family and the span constraint outside the fixed rational subspace. -/
theorem gauss_ratio_values_const {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι)
    (hn : ∀ i j, (num i j).intercept ∈ L) (hd : ∀ j, (den j).intercept ∈ L)
    {I : Set ℝ} (hc : IsClosed I) (ho : OrdConnected I) (hI : IsPreconnected I)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ℝ} (hx : x ∈ I) {ω : ι → ℝ}
    (hxω : gaussRatioValues num den x = ω) (hω : ω ∈ U) (hi : LinearIndependent ℚ ω)
    (hspan : ∀ h ∈ I, h ∉ L → gaussRatioValues num den h ∈ U →
      LinearIndependent ℚ (gaussRatioValues num den h) →
        L ≤ Submodule.span ℚ (range (gaussRatioValues num den h))) :
    EqOn (gaussRatioValues num den) (fun _ => ω) I := by
  classical
  refine gauss_values_const hcard hI hU (gaussRatioValues num den)
    (ratioPiece num den I hc ho) ?_ ?_ (fun a i => L.sub_mem (hn i (a.1 i)) (hd a.2))
    hx hxω hω hi hspan
  · ext h
    constructor
    · intro hh
      choose j hj using fun i => exists_minValue_eq (num i) h
      obtain ⟨k, hk⟩ := exists_minValue_eq den h
      apply mem_iUnion.mpr
      refine ⟨(j, k), hh, fun i q => ?_, fun q => ?_⟩
      · rw [← hj i]
        exact minValue_le (num i) h q
      · rw [← hk]
        exact minValue_le den h q
    · intro hh
      obtain ⟨a, ha⟩ := mem_iUnion.mp hh
      exact ha.1
  · intro a h hh
    funext i
    change minValue (num i) h - minValue den h =
      ((num i (a.1 i)).slope - (den a.2).slope) • h +
        ((num i (a.1 i)).intercept - (den a.2).intercept)
    rw [minValue_eq _ (hh.2.1 i), minValue_eq _ hh.2.2]
    simp only [GaussCostTerm.eval, sub_smul]
    abel

end Ratios

section EntryRatios

variable {ι : Type*} {τ δ : ι → Type*} [Fintype ι]
variable [∀ i, Fintype (τ i)] [∀ i, Nonempty (τ i)]
variable [∀ i, Fintype (δ i)] [∀ i, Nonempty (δ i)]
variable (num : (i : ι) → τ i → GaussCostTerm) (den : (i : ι) → δ i → GaussCostTerm)

/-- The affine minimum difference when each entry has its own denominator. -/
noncomputable def gaussEntryRatioValues (h : ℝ) (i : ι) : ℝ :=
  minValue (num i) h - minValue (den i) h

private noncomputable def entryRatioPiece (I : Set ℝ) (hc : IsClosed I) (ho : OrdConnected I)
    (a : ∀ i, τ i × δ i) : GaussValuePiece ι where
  domain := {h ∈ I | ∀ i,
    (∀ j, (num i (a i).1).eval h ≤ (num i j).eval h) ∧
    (∀ j, (den i (a i).2).eval h ≤ (den i j).eval h)}
  closed := by
    show IsClosed (I ∩ {h | _})
    apply hc.inter
    have hN : IsClosed (⋂ i, ⋂ j, {h : ℝ | (num i (a i).1).eval h ≤ (num i j).eval h}) :=
      isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (num i (a i).1).continuous_eval (num i j).continuous_eval
    have hD : IsClosed (⋂ i, ⋂ j, {h : ℝ | (den i (a i).2).eval h ≤ (den i j).eval h}) :=
      isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (den i (a i).2).continuous_eval (den i j).continuous_eval
    let A : Set ℝ := {h : ℝ | ∀ i,
      (∀ j, (num i (a i).1).eval h ≤ (num i j).eval h) ∧
      (∀ j, (den i (a i).2).eval h ≤ (den i j).eval h)}
    have he : A = (⋂ i, ⋂ j, {h : ℝ | (num i (a i).1).eval h ≤ (num i j).eval h}) ∩
          (⋂ i, ⋂ j, {h : ℝ | (den i (a i).2).eval h ≤ (den i j).eval h}) := by
      ext h
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun hh => ⟨fun i => (hh i).1, fun i => (hh i).2⟩,
        fun hh i => ⟨hh.1 i, hh.2 i⟩⟩
    change IsClosed A
    rw [he]
    exact hN.inter hD
  interval := by
    constructor
    intro x hx y hy h hh
    refine ⟨ho.out hx.1 hy.1 hh, fun i => ⟨fun j => ?_, fun j => ?_⟩⟩
    · exact (orderConnected_le (num i (a i).1) (num i j)).out
        ((hx.2 i).1 j) ((hy.2 i).1 j) hh
    · exact (orderConnected_le (den i (a i).2) (den i j)).out
        ((hx.2 i).2 j) ((hy.2 i).2 j) hh
  slope i := (num i (a i).1).slope - (den i (a i).2).slope
  intercept i := (num i (a i).1).intercept - (den i (a i).2).intercept

/-- The one-value rigidity argument also applies to individually represented fractions. -/
theorem gauss_entry_ratio_values_const {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hcard : Module.finrank ℚ L = Fintype.card ι)
    (hn : ∀ i j, (num i j).intercept ∈ L) (hd : ∀ i j, (den i j).intercept ∈ L)
    {I : Set ℝ} (hc : IsClosed I) (ho : OrdConnected I) (hI : IsPreconnected I)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {h₀ : ℝ} (hh₀ : h₀ ∈ I) {ω : ι → ℝ}
    (h₀ω : gaussEntryRatioValues num den h₀ = ω) (hω : ω ∈ U) (hi : LinearIndependent ℚ ω)
    (hspan : ∀ h ∈ I, h ∉ L → gaussEntryRatioValues num den h ∈ U →
      LinearIndependent ℚ (gaussEntryRatioValues num den h) →
        L ≤ Submodule.span ℚ (range (gaussEntryRatioValues num den h))) :
    EqOn (gaussEntryRatioValues num den) (fun _ => ω) I := by
  classical
  refine gauss_values_const hcard hI hU (gaussEntryRatioValues num den)
    (entryRatioPiece num den I hc ho) ?_ ?_
    (fun a i => L.sub_mem (hn i (a i).1) (hd i (a i).2)) hh₀ h₀ω hω hi hspan
  · ext h
    constructor
    · intro hh
      choose j hj using fun i => exists_minValue_eq (num i) h
      choose k hk using fun i => exists_minValue_eq (den i) h
      refine mem_iUnion.mpr ⟨fun i => (j i, k i), hh, fun i => ⟨fun r => ?_, fun r => ?_⟩⟩
      · rw [← hj i]
        exact minValue_le (num i) h r
      · rw [← hk i]
        exact minValue_le (den i) h r
    · intro hh
      obtain ⟨a, ha⟩ := mem_iUnion.mp hh
      exact ha.1
  · intro a h hh
    funext i
    change minValue (num i) h - minValue (den i) h =
      ((num i (a i).1).slope - (den i (a i).2).slope) • h +
        ((num i (a i).1).intercept - (den i (a i).2).intercept)
    rw [minValue_eq _ (hh.2 i).1, minValue_eq _ (hh.2 i).2]
    simp only [GaussCostTerm.eval, sub_smul]
    abel

end EntryRatios

end Counting
