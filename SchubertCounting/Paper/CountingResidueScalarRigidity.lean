module

public import SchubertCounting.Paper.CountingResidueChartPoint
public import SchubertCounting.Paper.CountingSchubertTransverseIncidence

/-! # First-order rigidity of a scalar chart solution -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type} [Field K]
local notation "σ" => Fin (numParams a a' z)

/-- Fixed-target incidence over dual numbers has zero variation in every scalar chart
parameter whenever the corresponding pair tangent kernel vanishes. -/
theorem fixed_scalar_pair_lift_snd_zero
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (T : Matrix (Fin n) (Fin n) K) (q : σ → K) (p : ChartPoint K n 1 a a' z)
    (hP : PairInjective p) (hTp : p.T = T.map (Matrix.scalar (Fin 1)))
    (hXp : ∀ j, p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j))
    (hYp : ∀ j, p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j))
    (q' : σ → DualNumber K) (hBase : ∀ i, (q' i).fst = q i)
    (b : Matrix (Fin n) (Fin n) (DualNumber K)) (hb : InUpperBorel b)
    (hEq : T.map (algebraMap K (DualNumber K)) * chartMatrix a' z (yPart (paramCount a z) q') =
        chartMatrix a z (xPart (paramCount a z) q') * b) :
    ∀ j, (q' j).snd = 0 := by
  let dx := paramCount a z
  let X j := Matrix.scalar (Fin 1) (xPart dx q' j)
  let Y j := Matrix.scalar (Fin 1) (yPart dx q' j)
  let b' := b.map (Matrix.scalar (Fin 1))
  have hx (j : ℕ) : (xPart dx q' j).fst = xPart dx q j := by
    unfold xPart
    split_ifs with h
    · exact hBase _
    · rfl
  have hy (j : ℕ) : (yPart dx q' j).fst = yPart dx q j := by
    unfold yPart
    split_ifs with h
    · exact hBase _
    · rfl
  have hX (j : ℕ) : fstBlk (X j) = p.x j := by
    rw [hXp]
    apply Matrix.ext
    intro x y
    have he : x = y := Subsingleton.elim x y
    subst y
    simpa only [X, fstBlk, Matrix.map_apply, Matrix.scalar_apply, diagonal_apply_eq] using hx j
  have hY (j : ℕ) : fstBlk (Y j) = p.y j := by
    rw [hYp]
    apply Matrix.ext
    intro x y
    have he : x = y := Subsingleton.elim x y
    subst y
    simpa only [Y, fstBlk, Matrix.map_apply, Matrix.scalar_apply, diagonal_apply_eq] using hy j
  have hT' : dualMat p.T 0 = (T.map (algebraMap K (DualNumber K))).map (Matrix.scalar (Fin 1)) := by
    rw [hTp]
    apply Matrix.ext
    intro i j
    apply Matrix.ext
    intro x y
    have he : x = y := Subsingleton.elim x y
    subst y
    simp [dualMat, dualBlk, liftBlk, Matrix.scalar_apply]
  have he : dualMat p.T 0 * chartMatrix a' z Y = chartMatrix a z X * b' := by
    change dualMat p.T 0 * chartMatrix a' z (fun j => Matrix.scalar (Fin 1) (yPart dx q' j)) =
      chartMatrix a z (fun j => Matrix.scalar (Fin 1) (xPart dx q' j)) * _
    dsimp only [b']
    rw [hT', ← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul,
      ← Matrix.map_mul, hEq]
  obtain ⟨hXε, hYε⟩ :=
    fixed_pair_lift_eps_zero p hz hP X Y hX hY b' (inUpperBorel_map_hom _ hb) he
  intro j
  by_cases h : j.val < dx
  · have hxε := congrArg (fun m : Matrix (Fin 1) (Fin 1) K => m 0 0) (hXε ⟨j.val, h⟩)
    have hIndex : xPart dx q' j.val = q' j := dite_eq_left ⟨j.isLt, h⟩
    simpa only [epsBlk, X, Matrix.map_apply, Matrix.scalar_apply, diagonal_apply_eq,
      hIndex, Matrix.zero_apply] using hxε
  · have hj : j.val < dx + paramCount a' z := j.isLt
    let k : Fin (paramCount a' z) := ⟨j.val - dx, by omega⟩
    have hIndex : yPart dx q' k.val = q' j := by
      unfold yPart
      split_ifs with hk
      · congr 1
        apply Fin.ext
        change dx + (j.val - dx) = j.val
        omega
      · exact (hk (by change dx + (j.val - dx) < _; omega)).elim
    have hyε := congrArg (fun m : Matrix (Fin 1) (Fin 1) K => m 0 0) (hYε k)
    simpa only [epsBlk, Y, Matrix.map_apply, Matrix.scalar_apply, diagonal_apply_eq,
      hIndex, Matrix.zero_apply] using hyε

end Counting
