module

public import SchubertCounting.Paper.CountingLocalTangent
public import SchubertCounting.Paper.CountingSchubertTransverseLower
public import SchubertCounting.Paper.CountingPerturbScaledUnique

/-! # The pair tangent isomorphism for scalar chart solutions -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Complete a scalar chart solution at an independent lower target to a point of the
three charts, keeping the specified target and the two original parameter tuples. -/
theorem exists_scalarChartPoint_of_independent
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    {T : Matrix (Fin n) (Fin n) K} (hT : IsLowerTri T)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col)
    {q : Fin (numParams a a' z) → K} (hq : ChartSolution a a' z T q) :
    ∃ p : ChartPoint K n 1 a a' z,
      p.T = T.map (Matrix.scalar (Fin 1)) ∧
      (∀ j, p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j)) ∧
      ∀ j, p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j) := by
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  obtain ⟨U, τ, V, hU, hτ, hV, hfac⟩ := exists_factor_of_indep hT hind
  obtain ⟨hq0, b, hb, he⟩ := hq
  obtain ⟨bi, hbi, -, hbr⟩ := hb.exists_inv
  have hs : IsPairSolution a a' z T (chartMatrix a z x) (chartMatrix a' z y) := by
    refine ⟨inRichardson_chartMatrix hz (isUnit_xPart hq0),
      inRichardson_chartMatrix hz' (isUnit_yPart hq0), bi, hbi, ?_⟩
    change chartMatrix a z x = T * chartMatrix a' z y * bi
    rw [he, Matrix.mul_assoc, hbr, Matrix.mul_one]
  obtain ⟨-, ζ, hζ, c, hc, hF⟩ :=
    thirdChart_of_generic (T := T) hz' hdim (fun r c hrc => hT r c hrc) hind hU hτ hV hfac hs
  exact ⟨scalarChartPoint x y ζ T U τ V b c (isUnit_xPart hq0) (isUnit_yPart hq0)
    (fun j => isUnit_iff_ne_zero.mpr (hζ j)) hT hb he hU hτ hV hfac hc hF,
    rfl, fun _ => rfl, fun _ => rfl⟩

/-- The chart point obtained from a scalar solution at an independent target has zero
kernel in the fixed-target pair equations. -/
theorem exists_scalarChartPoint_pairInjective [PerfectField k] [Infinite k]
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    {T : Matrix (Fin n) (Fin n) K} (hT : IsLowerTri T)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col)
    {q : Fin (numParams a a' z) → K} (hq : ChartSolution a a' z T q) :
    ∃ p : ChartPoint K n 1 a a' z, PairInjective p ∧
      p.T = T.map (Matrix.scalar (Fin 1)) ∧
      (∀ j, p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j)) ∧
      ∀ j, p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j) := by
  obtain ⟨p, hT', hx, hy⟩ :=
    exists_scalarChartPoint_of_independent hz hz' hdimThird hT hind hq
  have hTscalar : scalarBlockMatrix p.T = T := by
    rw [hT']
    ext i j
    change Matrix.scalar (Fin 1) (T i j) 0 0 = T i j
    simp
  have hInd : AlgebraicIndependent k (fun e : LowerPos n => scalarBlockMatrix p.T e.row e.col) := by
    rw [hTscalar]
    exact hind
  exact ⟨p, pairInjective_of_iso (pair_tangent_iso_of_independent_lower p hz hz' hdim hInd),
    hT', hx, hy⟩

end Counting
