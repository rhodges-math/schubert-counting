module

public import SchubertCounting.Paper.CountingGaussTransferAffineCoords
public import Mathlib.RingTheory.Localization.Integer

/-!
# The one-value argument for split target blocks

A target entry in the cyclic division algebra is represented by a block of
rational entries after splitting. A common denominator for each block
makes its least entry value a difference of two finite affine minima.
-/

@[expose] public section

namespace Counting

open MvPolynomial Finset Set GaussCostTerm
open WithTop.LinearOrderedAddCommGroup

variable {K σ κ : Type*} [Field K] [Fintype σ] [Fintype κ]

/-- The field of rational functions over `K` in the variables `σ`. -/
abbrev RF (K σ : Type*) [Field K] := FractionRing (MvPolynomial σ K)
/-- The terms of a block of polynomials: an index `j` with a monomial in the support of
`p j`. -/
abbrev BlockTerms (p : κ → MvPolynomial σ K) := Σ j, {m // m ∈ (p j).support}

/-- A block with a common denominator has the minimum over all terms of all
its numerators, less the denominator minimum. -/
theorem weightedGaussFrac_block_mk'_min (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ)
    (p : κ → MvPolynomial σ K) (q : nonZeroDivisors (MvPolynomial σ K))
    [Nonempty (BlockTerms p)] [Nonempty {m // m ∈ (q : MvPolynomial σ K).support}]
    (h : ℝ) :
    univ.inf (fun j => weightedGaussFrac ν (affineMonomialWeight w s h)
      (IsLocalization.mk' (RF K σ) (p j) q)) =
      ↑(minValue (fun m : BlockTerms p => affineGaussTerm ν w s (p m.1) m.2) h -
        minValue (affineGaussTerm ν w s q.1) h) := by
  classical
  let num (m : BlockTerms p) := affineGaussTerm ν w s (p m.1) m.2
  let den := minValue (affineGaussTerm ν w s q.1) h
  change _ = (↑(minValue num h - den) : WithTop ℝ)
  have hden : weightedGauss ν (affineMonomialWeight w s h) q.1 = ↑den :=
    weightedGauss_eq_min_affine ν w s q.1 h
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_minValue_eq num h
    refine (Finset.inf_le (Finset.mem_univ m.1)).trans ?_
    rw [weightedGaussFrac_mk', hden, WithTop.LinearOrderedAddCommGroup.coe_sub, hm]
    change _ ≤ (↑((affineGaussTerm ν w s (p m.1) m.2).eval h) : WithTop ℝ) - ↑den
    rw [← weightedTerm_eq_affineGaussTerm ν w s (p m.1) h m.2, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add (weightedGauss_le_term _ _ _ _) le_rfl
  · rw [Finset.le_inf_iff]
    intro j _
    rw [weightedGaussFrac_mk', hden, WithTop.LinearOrderedAddCommGroup.coe_sub, sub_eq_add_neg,
        sub_eq_add_neg]
    refine add_le_add ((le_weightedGauss_iff _ _).mpr fun m => ?_) le_rfl
    by_cases hm : m ∈ (p j).support
    · rw [weightedTerm_eq_affineGaussTerm ν w s (p j) h ⟨m, hm⟩, WithTop.coe_le_coe]
      exact minValue_le num h ⟨j, m, hm⟩
    · simp [weightedTerm, notMem_support_iff.mp hm]

variable {r : Type*} [Fintype r]

/-- The real value of a split block is the least value among its entries. -/
noncomputable def affineBlockValue (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ) (x : κ → RF K σ) (h : ℝ) : ℝ :=
  (univ.inf fun j => weightedGaussFrac ν (affineMonomialWeight w s h) (x j)).untopD 0

/-- Apply one-value rigidity to a family of nonzero blocks, allowing zero
entries within each block. -/
theorem weightedGaussFrac_block_values_const (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ)
    (x : r → κ → RF K σ) (hx : ∀ i, ∃ j, x i j ≠ 0)
    {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hw : ∀ m, w m ∈ L) (hν : ∀ a : K, val0 ν a ∈ L)
    (hcard : Module.finrank ℚ L = Fintype.card r)
    {I : Set ℝ} (hc : IsClosed I) (ho : OrdConnected I) (hI : IsPreconnected I)
    {U : Set (r → ℝ)} (hU : IsOpen U) {h₀ : ℝ} (hh₀ : h₀ ∈ I) {ω : r → ℝ}
    (h₀ω : (fun i => affineBlockValue ν w s (x i) h₀) = ω)
    (hω : ω ∈ U) (hωind : LinearIndependent ℚ ω)
    (hspan : ∀ h ∈ I, h ∉ L →
      let v := fun i => affineBlockValue ν w s (x i) h
      v ∈ U → LinearIndependent ℚ v → L ≤ Submodule.span ℚ (range v)) :
    EqOn (fun h i => affineBlockValue ν w s (x i) h) (fun _ => ω) I := by
  classical
  have rep (i : r) : ∃ (q : nonZeroDivisors (MvPolynomial σ K))
      (p : κ → MvPolynomial σ K), ∀ j, IsLocalization.mk' (RF K σ) (p j) q = x i j := by
    obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (MvPolynomial σ K)) (x i)
    choose p hp using hq
    refine ⟨q, p, fun j => (IsLocalization.eq_mk'_iff_mul_eq.mpr ?_).symm⟩
    have hj := (hp j).symm
    rwa [Algebra.smul_def, mul_comm] at hj
  choose q p hrep using rep
  let (i : r) : Nonempty (BlockTerms (p i)) := by
    obtain ⟨j, hj⟩ := hx i
    have hp : p i j ≠ 0 := fun h => hj (by rw [← hrep i j, h, IsLocalization.mk'_zero])
    obtain ⟨m, hm⟩ := support_nonempty.mpr hp
    exact ⟨⟨j, m, hm⟩⟩
  let (i : r) : Nonempty {m // m ∈ (q i : MvPolynomial σ K).support} :=
    Finset.nonempty_coe_sort.mpr (support_nonempty.mpr (nonZeroDivisors.coe_ne_zero _))
  let num (i : r) (m : BlockTerms (p i)) := affineGaussTerm ν w s (p i m.1) m.2
  let den (i : r) := affineGaussTerm ν w s (q i).1
  have hvalue (h : ℝ) : (fun i => affineBlockValue ν w s (x i) h) =
      gaussEntryRatioValues num den h := by
    funext i
    simp only [affineBlockValue, ← hrep, weightedGaussFrac_block_mk'_min, WithTop.untopD_coe]
    rfl
  intro h hh
  change (fun i => affineBlockValue ν w s (x i) h) = ω
  rw [hvalue]
  refine gauss_entry_ratio_values_const num den hcard
    (fun _ _ => L.add_mem (hν _) (hw _)) (fun _ _ => L.add_mem (hν _) (hw _))
    hc ho hI hU hh₀ ((hvalue h₀).symm.trans h₀ω) hω hωind ?_ hh
  intro a ha hna hua hia
  rw [← hvalue] at hua hia ⊢
  exact hspan a ha hna hua hia

end Counting
