module

public import SchubertCounting.Paper.CountingGaussTransferCyclicPath
public import SchubertCounting.Paper.CountingGaussTransferCyclicRigidity

/-!
# Rigidity for the symbolic cyclic interpolation

The cyclic increments and separate anchor coordinates supply the
realization of the symbolic tensor path at each common cost. Their fixed
primary weights and exact split block formulas verify the hypotheses of
cyclic graph rigidity.
-/

@[expose] public section

namespace Counting.GaussSeries

open SkewFields Matrix BruhatIntervals.TypeA Set Incidence
open scoped Kronecker Counting.GaussSeries

variable {n : ℕ} {u v w₀ : Equiv.Perm (Fin n)}
local notation "a" => Fin.revPerm * u
local notation "a′" => Fin.revPerm * v
local notation "z" => Fin.revPerm * w₀

variable {D F c : Type*} [DivisionRing D] [Field F] [Fintype c] [DecidableEq c]

local notation "Idx" => ChartAnchorVar u v w₀
local notation "CIdx" => c × c
local notation "Vars" => CyclicPathVar u v w₀ c
local notation "RF" => FractionRing (MvPolynomial Vars F)
local notation "AIdx" => (AllowedPos z × CIdx)
local notation "RIdx" => (LowerPos n × CIdx)

/-- The first chart factor `shearX a z` at the symbolic split blocks of the first
parameters. -/
noncomputable def symbolicLeftChart (φ : D →+* Matrix c c F) (b : CIdx → D) :
    Matrix (Fin n) (Fin n) (Matrix c c RF) :=
  shearX a z (extendParams fun i => cyclicPathBlock φ b 1 (Sum.inl i : Idx))

/-- The second chart factor `shearXInv a′ z` at the symbolic split blocks of the second
parameters. -/
noncomputable def symbolicRightChart (φ : D →+* Matrix c c F) (b : CIdx → D) :
    Matrix (Fin n) (Fin n) (Matrix c c RF) :=
  shearXInv a′ z (extendParams fun i => cyclicPathBlock φ b 1 (Sum.inr (Sum.inl i) : Idx))

/-- The tensor incidence using the symbolic cyclic interpolation blocks. -/
noncomputable def cyclicPathIncidence (φ : D →+* Matrix c c F) (b : CIdx → D) :
    Matrix RIdx AIdx RF :=
  fun p q => ((symbolicLeftChart φ b p.1.row q.1.1.row) ⊗ₖ
    (symbolicRightChart φ b q.1.1.col p.1.col)ᵀ) p.2 q.2

/-- The symbolic independent anchor blocks in row-wise order. -/
noncomputable def cyclicPathAnchors (φ : D →+* Matrix c c F) (b : CIdx → D) : AIdx → RF :=
  fun p => (cyclicPathBlock φ b 0 (Sum.inr (Sum.inr p.1) : Idx))ᵀ.vec p.2

private theorem map_extendParams {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {d : ℕ} (x : Fin d → R) : f ∘ extendParams x = extendParams (f ∘ x) := by
  funext j
  simp only [Function.comp_apply, extendParams]
  split_ifs <;> simp

private theorem map_shearX {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p q : Equiv.Perm (Fin n)) (x : ℕ → R) :
    (shearX p q x).map f = shearX p q (f ∘ x) := by
  simpa only [shearX, map_one] using
    shearList_map f 1 (insertionWord p) (scanChoices p q) x

private theorem map_shearXInv {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p q : Equiv.Perm (Fin n)) (x : ℕ → R) :
    (shearXInv p q x).map f = shearXInv p q (f ∘ x) := by
  simpa only [shearXInv, map_one] using
    shearListInv_map f 1 (insertionWord p) (scanChoices p q) x

variable [cycOrder : LinearOrder (CyclicPathVar u v w₀ c)]
variable [cycWF : @WellFoundedLT (CyclicPathVar u v w₀ c) cycOrder.toLT]

/-- Evaluation of the symbolic incidence agrees with the split incidence
of the cyclic chart parameters. -/
theorem cyclicPathIncidence_eval (φ : D →+* Matrix c c F) (b : CIdx → D) (β : Idx → ℝ) (h : ℝ) :
    (cyclicPathIncidence φ b).map (commFractionSeries (cyclicPathWeight (c := c) β h)) =
      splitIncidenceMatrix (splitSeriesHom φ)
        (shearX a z (extendParams fun i => cyclicPathValue b β h 1 (Sum.inl i)))
        (shearXInv a′ z (extendParams fun i => cyclicPathValue b β h 1 (Sum.inr (Sum.inl i)))) := by
  let f := commFractionSeries (K := F) (cyclicPathWeight (c := c) β h)
  let x (i : Fin (paramCount a z)) := cyclicPathValue b β h 1 (Sum.inl i)
  let y (i : Fin (paramCount a′ z)) := cyclicPathValue b β h 1 (Sum.inr (Sum.inl i))
  have hX : (shearX a z (extendParams x)).map (splitSeriesHom φ) =
      (symbolicLeftChart φ b).map f.mapMatrix := by
    rw [map_shearX, map_extendParams, symbolicLeftChart, map_shearX, map_extendParams]
    exact congrArg (fun xs => shearX a z (extendParams xs)) (funext fun i =>
      split_cyclicPathValue φ b β h 1 (Sum.inl i))
  have hY : (shearXInv a′ z (extendParams y)).map (splitSeriesHom φ) =
      (symbolicRightChart φ b).map f.mapMatrix := by
    rw [map_shearXInv, map_extendParams, symbolicRightChart, map_shearXInv, map_extendParams]
    exact congrArg (fun xs => shearXInv a′ z (extendParams xs)) (funext fun i =>
      split_cyclicPathValue φ b β h 1 (Sum.inr (Sum.inl i)))
  apply Matrix.ext
  intro p q
  have hx := congrArg (fun N => N p.1.row q.1.1.row p.2.1 q.2.1) hX
  have hy := congrArg (fun N => N q.1.1.col p.1.col q.2.2 p.2.2) hY
  change (cyclicPathIncidence φ b).map f p q = _
  simp only [Matrix.map_apply, cyclicPathIncidence, splitIncidenceMatrix, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, map_mul]
  simpa only [Matrix.map_apply, RingHom.mapMatrix_apply, x, y] using
    (congrArg₂ (· * ·) hx hy).symm

/-- Evaluating the symbolic anchor blocks agrees with splitting the cyclic
anchor values. -/
theorem cyclicPathAnchors_eval (φ : D →+* Matrix c c F) (b : CIdx → D) (β : Idx → ℝ) (h : ℝ) :
    commFractionSeries (cyclicPathWeight (c := c) β h) ∘ cyclicPathAnchors φ b =
      packSplitSource (splitSeriesHom φ)
          (fun j => cyclicPathValue b β h 0 (Sum.inr (Sum.inr j))) := by
  funext p
  have he := split_cyclicPathValue φ b β h 0 (Sum.inr (Sum.inr p.1))
  exact (congrArg (fun M => M p.2.1 p.2.2) he).symm

/-- The symbolic tensor graph for the updated cyclic path has fixed target
values through all nonnegative auxiliary costs. -/
theorem cyclicPath_graph_values_const (k : Type*) [Field k] [Algebra k D] [FiniteDimensional k D]
    (hbal : (permutationCoxeterSystem n).length w₀ =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a′)
    (φ : D →+* Matrix c c F) (hφ : Function.Injective φ)
    (b : CIdx → D) (hb : ∃ j, b j ≠ 0) (β : Idx → ℝ)
    (obs : AllowedPos z → LowerPos n)
    (U : (Matrix AIdx AIdx RF)ˣ)
    (hU : (U : Matrix AIdx AIdx RF) =
      (cyclicPathIncidence φ b).submatrix (fun j => (obs j.1, j.2)) id)
    (T : RIdx → RF)
    (hT : T = (cyclicPathIncidence φ b * (↑U⁻¹ : Matrix AIdx AIdx RF)) *ᵥ cyclicPathAnchors φ b)
    (hTne : ∀ e : LowerPos n, ∃ j : CIdx, T (e, j) ≠ 0)
    (hcard : Module.finrank ℚ (Submodule.span ℚ (range β)) = Fintype.card (LowerPos n))
    {h₀ : ℝ} (hh₀ : 0 ≤ h₀) {ω : LowerPos n → ℝ}
    (h₀ω : (fun e => affineBlockValue zeroConstantValuation
      (gaussCosts (cyclicCoordinateCost (c := c) β)) (gaussCosts cyclicCoordinateSlope)
        (fun j : CIdx => T (e, j)) h₀) = ω)
    (hmω : IsStrictMongeValue ω) (hiω : LinearIndependent ℚ ω) :
    EqOn (fun h e => affineBlockValue zeroConstantValuation
      (gaussCosts (cyclicCoordinateCost (c := c) β)) (gaussCosts cyclicCoordinateSlope)
        (fun j : CIdx => T (e, j)) h) (fun _ => ω) (Ici 0) := by
  let L := Submodule.span ℚ (range β)
  let _ : FiniteDimensional ℚ L := FiniteDimensional.span_of_finite _ (finite_range β)
  refine cyclicGaussBlockValues_const k hbal ha ha' φ hφ (gaussCosts (cyclicCoordinateCost β))
    (gaussCosts cyclicCoordinateSlope) (cyclicPathIncidence φ b) obs (cyclicPathAnchors φ b) U hU
    T hT hTne isClosed_Ici ordConnected_Ici isPreconnected_Ici
    (fun h i => cyclicPathValue b β h 1 (Sum.inl i))
    (fun h i => cyclicPathValue b β h 1 (Sum.inr (Sum.inl i)))
    (fun h i => cyclicPathValue b β h 0 (Sum.inr (Sum.inr i))) β
    ?_ (fun h _ => (cyclicPathIncidence_eval φ b β h).symm)
    (fun h _ => (cyclicPathAnchors_eval φ b β h).symm) ?_ le_rfl hcard hh₀ h₀ω hmω hiω
  · intro h hh
    funext i
    rcases i with i | i
    · exact cyclicPathValue_parameter b β h hh (Sum.inl i)
    rcases i with i | i
    · exact cyclicPathValue_parameter b β h hh (Sum.inr (Sum.inl i))
    · exact cyclicPathValue_anchor b hb β h i
  · intro m
    change gaussCosts (cyclicCoordinateCost (c := c) β) m ∈ L
    rw [gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum]
    apply L.sum_mem
    intro i _
    refine L.nsmul_mem ?_ _
    cases i with
    | inl i => exact Submodule.subset_span (mem_range_self i)
    | inr i => exact L.zero_mem

end Counting.GaussSeries
