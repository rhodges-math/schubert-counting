module

public import SchubertCounting.Paper.CountingSpanGenericValuation
public import SchubertCounting.Paper.CountingSpanChartValues

/-! # The geometric generic points lie in the two open charts -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SchubertIntersections

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- A descent-free path is the open chart with its finite omission parameters extended by one. -/
theorem DeodharPath.exists_openChartParams {a z : Equiv.Perm (Fin n)}
    (p : DeodharPath K a z) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hd : p.steps.count .down = 0) :
    ∃ q : ℕ → K, (∀ j, q j ≠ 0) ∧ p.repr = chartMatrix a z q := by
  let x (i : Fin (paramCount a z)) := p.coeff i
  have hx (i : Fin (paramCount a z)) : IsUnit (x i) := by
    have hi : i.val < deodharCount p.steps := by rw [p.count_eq_paramCount hz hd]; exact i.isLt
    exact isUnit_iff_ne_zero.mpr
      (omissionCoeffs_ne_zero p.staysNe (mem_omissionCoeffs_of_no_down hd i hi))
  refine ⟨extendParams x, fun i => (isUnit_extendParams hx i).ne_zero, ?_⟩
  rw [p.repr_eq_chart hd, chartMatrix_eq hz, chartMatrix_eq hz]
  have hq : shearX a z p.coeff = shearX a z (extendParams x) :=
    shearX_congr a z fun j hj => by simp [extendParams, hj, x]
  rw [hq]

/-- The generic flag-pair solution count, with chart coverage proved by the three-flag span
proposition at independent real Monge values. -/
theorem geometricGenericTarget_pairCount (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (ha' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v))
    {ω : LowerPos n → ℝ} (hω : LinearIndependent ℚ ω) (hm : IsStrictMongeValue ω) :
    PairCount (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
      (geometricGenericTarget n) (schubertCoefficient u v w) := by
  refine ⟨geometricGenericTarget_count u v w hbal, ?_⟩
  intro F G h
  cases n with
  | zero =>
    exact ⟨fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_ne_zero,
      ⟨1, inUpperBorel_one, Matrix.ext fun i => i.elim0⟩,
      ⟨1, inUpperBorel_one, Matrix.ext fun i => i.elim0⟩⟩
  | succ m =>
    let ν := geometricGenericValuation ω
    have hv : (fun e : LowerPos (m + 1) =>
        val0 ν (geometricGenericTarget (m + 1) e.row e.col)) = ω :=
      geometricGenericValuation_target_val0 ω
    have hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) =>
        (AddMonoidHom.id ℝ) (val0 ν (geometricGenericTarget (m + 1) e.row e.col))) := by
      change LinearIndependent ℚ (fun e : LowerPos (m + 1) =>
        val0 ν (geometricGenericTarget (m + 1) e.row e.col))
      rwa [hv]
    obtain ⟨hF, hG, b, hb, he⟩ := h
    obtain ⟨B, hB, -, hbB⟩ := hb.exists_inv
    have hE : geometricGenericTarget (m + 1) * G = F * B := by
      rw [he, Matrix.mul_assoc, hbB, Matrix.mul_one]
    obtain ⟨A⟩ := exists_threeFlagSpan ν (AddMonoidHom.id ℝ) hbal
      (fun _ _ hij => geometricGenericTarget_lower hij)
      (fun _ _ hji => geometricGenericTarget_ne_zero hji) (hv.symm ▸ hm) hi hF hG hB hE
    obtain ⟨x, hx, heF⟩ := A.firstPath.exists_openChartParams ha A.first_stays
    obtain ⟨y, hy, heG⟩ := A.secondPath.exists_openChartParams ha' A.second_stays
    exact ⟨x, y, hx, hy, ⟨A.firstRight, A.firstRightBorel, A.first_eq.trans
      (congrArg (· * A.firstRight) heF)⟩, ⟨A.secondRight, A.secondRightBorel, A.second_eq.trans
      (congrArg (· * A.secondRight) heG)⟩⟩

/-- The cardinality in the two open charts of the real-valued geometric generic target. -/
theorem genericTarget_card_chartSolution (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (ha' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v))
    {ω : LowerPos n → ℝ} (hω : LinearIndependent ℚ ω) (hm : IsStrictMongeValue ω) :
    Nat.card {q // ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
      (geometricGenericTarget n) q} = schubertCoefficient u v w :=
  card_chartSolution ha ha' (geometricGenericTarget_pairCount u v w hbal ha ha' hω hm)

end Counting
