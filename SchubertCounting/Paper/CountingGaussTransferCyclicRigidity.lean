module

public import SchubertCounting.Paper.CountingGaussTransferCommFraction
public import SchubertCounting.Paper.CountingGaussTransferCyclicSplitGeometry
public import SchubertCounting.Paper.CountingGaussTransferSplitProjection
public import SchubertCounting.Paper.CountingGaussTransferReal

/-!
# The common-cost rigidity of the cyclic tensor graph

The ordinary split rational graph can be expanded at each chosen cost.
The cyclic anchor solve provides a chart incidence with those
same target values. The flag span theorem then supplies the span premise
of block Gauss rigidity.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields Matrix BruhatIntervals.TypeA MvPolynomial Set
open scoped Counting.GaussSeries

variable {D F σ c : Type*} [DivisionRing D]
variable [Field F] [Fintype σ] [LinearOrder σ] [WellFoundedLT σ] [Fintype c] [DecidableEq c]
variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}

local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀
local notation "CIdx" => (c × c)
local notation "AIdx" => (AllowedPos z × CIdx)
local notation "RIdx" => (LowerPos n × CIdx)
local notation "RF" => FractionRing (MvPolynomial σ F)
local notation "G" => Multiplicative (GaussRefinedGroup ℝ σ)

private theorem map_anchor_square {R S i j : Type*} [Ring R] [Ring S] [Fintype j] [DecidableEq j]
    (f : R →+* S) (M : Matrix i j R) (obs : j → i) (U : (Matrix j j R)ˣ)
    (hU : (U : Matrix j j R) = M.submatrix obs id) :
    (Units.map (f.mapMatrix.toMonoidHom) U : Matrix j j S) =
      (M.map f).submatrix obs id :=
  congrArg (fun m : Matrix j j R => m.map f) hU

/-- When the symbolic split matrices are realized by cyclic chart matrices
and the parameter and anchor weights are fixed, their block graph has
constant values on an admissible auxiliary-cost interval. -/
theorem cyclicGaussBlockValues_const (k : Type*) [Field k] [Algebra k D] [FiniteDimensional k D]
    (hbal : (permutationCoxeterSystem n).length w₀ =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    (φ₀ : D →+* Matrix c c F) (hφ₀ : Function.Injective φ₀)
    (cost : (σ →₀ ℕ) →+ ℝ) (slope : (σ →₀ ℕ) →+ ℚ)
    (M : Matrix RIdx AIdx RF) (obs : AllowedPos z → LowerPos n) (tr : AIdx → RF)
    (U : (Matrix AIdx AIdx RF)ˣ)
    (hU : (U : Matrix AIdx AIdx RF) = M.submatrix (fun j => (obs j.1, j.2)) id)
    (T : RIdx → RF)
    (hT : T = (M * (↑U⁻¹ : Matrix AIdx AIdx RF)) *ᵥ tr)
    (hTne : ∀ e : LowerPos n, ∃ j : CIdx, T (e, j) ≠ 0)
    {I : Set ℝ} (hc : IsClosed I) (ho : OrdConnected I) (hI : IsPreconnected I)
    (x : ℝ → Fin (paramCount a z) → MNSeries G D)
    (y : ℝ → Fin (paramCount a′ z) → MNSeries G D) (t : ℝ → AllowedPos z → MNSeries G D)
    (β : Incidence.ChartAnchorVar u v w₀ → ℝ)
    (hβ : ∀ h ∈ I,
      let ν : AddValuation (MNSeries G D) (WithTop ℝ) := leadingVal.map projectGauss rfl
      (Sum.elim (fun i => ν (x h i))
        (Sum.elim (fun i => ν (y h i)) (fun i => ν (t h i))) :
          Incidence.ChartAnchorVar u v w₀ → WithTop ℝ) = fun i => ↑(β i))
    (hM : ∀ h ∈ I,
      let valMap := commFractionSeries (affineMonomialWeight cost slope h)
      Incidence.splitIncidenceMatrix (splitSeriesHom φ₀)
        (shearX a z (extendParams (x h))) (shearXInv a′ z (extendParams (y h))) = M.map valMap)
    (ht : ∀ h ∈ I,
      Incidence.packSplitSource (splitSeriesHom φ₀) (t h) =
        commFractionSeries (affineMonomialWeight cost slope h) ∘ tr)
    {L : Submodule ℚ ℝ} [FiniteDimensional ℚ L]
    (hCost : ∀ m, cost m ∈ L) (hL : L ≤ Submodule.span ℚ (range β))
    (hcard : Module.finrank ℚ L = Fintype.card (LowerPos n))
    {h₀ : ℝ} (hh₀ : h₀ ∈ I) {ω : LowerPos n → ℝ}
    (h₀ω : (fun e => affineBlockValue zeroConstantValuation cost slope (fun j => T (e, j)) h₀) = ω)
    (hmω : IsStrictMongeValue ω) (hiω : LinearIndependent ℚ ω) :
    EqOn (fun h e => affineBlockValue zeroConstantValuation cost slope (fun j => T (e, j)) h)
      (fun _ => ω) I := by
  let ν : AddValuation (MNSeries G D) (WithTop ℝ) := leadingVal.map projectGauss rfl
  let νF : AddValuation (MNSeries G F) (WithTop ℝ) := leadingVal.map projectGauss rfl
  let φ : MNSeries G D →+* Matrix c c (MNSeries G F) := splitSeriesHom φ₀
  let _ : FiniteDimensional (MNSeries G k) (MNSeries G D) :=
    Module.Finite.of_basis (seriesBasis (Module.finBasis k D))
  have hSpanVal (d : MNSeries G D) :
      ν d = Finset.univ.inf fun j : CIdx => νF (φ d j.1 j.2) :=
    leadingVal_map_eq_split_inf φ₀ hφ₀ projectGauss rfl d
  refine weightedGaussFrac_block_values_const zeroConstantValuation cost slope
    (fun e j => T (e, j)) hTne hCost ?_ hcard hc ho hI isOpen_strictMongeValue_real
    hh₀ h₀ω hmω hiω ?_
  · intro b
    by_cases hb : b = 0
    · simp [hb]
    · rw [val0, zeroConstantValuation_of_ne hb]
      exact L.zero_mem
  intro h hh _ values hm hi
  let f := commFractionSeries (K := F) (affineMonomialWeight cost slope h)
  let U₁ := Units.map (f.mapMatrix.toMonoidHom) U
  let X := shearX a z (extendParams (x h))
  let Y := shearXInv a′ z (extendParams (y h))
  have hU₁ : (U₁ : Matrix AIdx AIdx (MNSeries G F)) = Incidence.splitAnchorMatrix φ X Y obs := by
    have he : Incidence.splitIncidenceMatrix φ X Y = M.map f := hM h hh
    have hsub := congrArg (fun m : Matrix RIdx AIdx (MNSeries G F) =>
      m.submatrix (fun j : AIdx => (obs j.1, j.2)) id) he.symm
    exact (map_anchor_square f M (fun j : AIdx => (obs j.1, j.2)) U hU).trans hsub
  have hUinv : (↑U₁⁻¹ : Matrix AIdx AIdx (MNSeries G F)) =
      (↑U⁻¹ : Matrix AIdx AIdx RF).map f := by
    exact Units.coe_map_inv (f.mapMatrix.toMonoidHom) U
  have hT₁ : f ∘ T =
      ((Incidence.splitIncidenceMatrix φ X Y) *
        (↑U₁⁻¹ : Matrix AIdx AIdx (MNSeries G F))) *ᵥ Incidence.packSplitSource φ (t h) := by
    rw [hT, ht h hh, hUinv, hM h hh, ← Matrix.map_mul]
    funext j
    exact RingHom.map_mulVec f _ _ j
  have hValues (j : Incidence.ChartAnchorVar u v w₀) :
      (Sum.elim (fun i => ν (x h i)) (Sum.elim (fun i => ν (y h i)) (fun i => ν (t h i)))) j =
        (↑(β j) : WithTop ℝ) :=
    congrFun (hβ h hh) j
  have hxne (i : Fin (paramCount a z)) : x h i ≠ 0 := by
    intro hzero
    have he := hValues (Sum.inl i)
    change ν (x h i) = ↑(β (Sum.inl i)) at he
    rw [hzero, ν.map_zero] at he
    exact WithTop.top_ne_coe he
  have hyne (i : Fin (paramCount a′ z)) : y h i ≠ 0 := by
    intro hzero
    have he := hValues (Sum.inr (Sum.inl i))
    change ν (y h i) = ↑(β (Sum.inr (Sum.inl i))) at he
    rw [hzero, ν.map_zero] at he
    exact WithTop.top_ne_coe he
  have hβ' :
      (Sum.elim (fun i => val0 ν (x h i))
        (Sum.elim (fun i => val0 ν (y h i)) (fun i => val0 ν (t h i))) :
          Incidence.ChartAnchorVar u v w₀ → ℝ) = β := by
    funext j
    rcases j with j | j
    · exact congrArg (WithTop.untopD 0) (hValues (Sum.inl j))
    rcases j with j | j
    · exact congrArg (WithTop.untopD 0) (hValues (Sum.inr (Sum.inl j)))
    · exact congrArg (WithTop.untopD 0) (hValues (Sum.inr (Sum.inr j)))
  have hω' : (fun e => affineBlockValue zeroConstantValuation cost slope (fun j => T (e, j)) h) =
      fun e => (Finset.univ.inf fun j : CIdx => νF ((f ∘ T) (e, j))).untopD 0 := by
    funext e
    change (Finset.univ.inf fun j : CIdx =>
      weightedGaussFrac zeroConstantValuation (affineMonomialWeight cost slope h)
          (T (e, j))).untopD 0 =
      (Finset.univ.inf fun j : CIdx => νF (f (T (e, j)))).untopD 0
    simp only [← commFractionSeries_gauss]
    rfl
  apply hL.trans
  rw [← hβ']
  exact Incidence.span_of_split_cyclic_target (MNSeries G k) hbal ha ha' φ
    (splitSeriesHom_injective φ₀ hφ₀) ν νF hSpanVal (x h) (y h) hxne hyne obs (t h)
    U₁ hU₁ (f ∘ T) hT₁
    (fun e => by
      obtain ⟨j, hj⟩ := hTne e
      exact ⟨j, (map_ne_zero_iff f (commFractionSeries_injective _)).mpr hj⟩) _ hω' hm hi

end Counting.GaussSeries
