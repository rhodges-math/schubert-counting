module

public import SchubertCounting.Paper.CountingSpanThreeFlags
public import SchubertCounting.Paper.CountingChartsInverse

/-! # The original two incidence chart lists lie in the target value space -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

omit [DivisionRing K] in
/-- Without descents, every consumed parameter appears in the omission list. -/
theorem mem_omissionCoeffs_of_no_down {s : List DeodharStep} {q : ℕ → K}
    (hd : s.count .down = 0) (j : ℕ) (hj : j < deodharCount s) :
    q j ∈ omissionCoeffs s q := by
  induction s generalizing q j with
  | nil => simp [deodharCount] at hj
  | cons a s ih =>
    cases a with
    | up => exact ih (by simpa using hd) j (by simpa [deodharCount] using hj)
    | stay =>
      cases j with
      | zero => exact List.mem_cons_self ..
      | succ j =>
        apply List.mem_cons_of_mem
        have h' : j < deodharCount s := by
          simp only [deodharCount, List.count_cons] at hj ⊢
          simp at hj
          omega
        exact ih (by simpa using hd) j h'
    | down => simp at hd

/-- The number of consumed parameters is the chart dimension when there are no descents. -/
theorem DeodharPath.count_eq_paramCount {a z : Equiv.Perm (Fin n)} (p : DeodharPath K a z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (hd : p.steps.count .down = 0) :
    deodharCount p.steps = paramCount a z := by
  have h := p.omissions_add_descents
  rw [hd, mul_zero, add_zero, length_omissionCoeffs] at h
  simpa [deodharCount, hd, paramCount_eq hz] using h

/-- At a descent-free path representing an open chart, each original chart coefficient equals
the corresponding omitted coefficient. -/
theorem DeodharPath.chart_coefficient_eq {a z : Equiv.Perm (Fin n)} (p : DeodharPath K a z)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (hd : p.steps.count .down = 0)
    {x : Fin (paramCount a z) → K} (hx : ∀ j, x j ≠ 0)
    {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b)
    (he : chartMatrix a z (extendParams x) = p.repr * b) (j : Fin (paramCount a z)) :
    x j = p.coeff j := by
  have hCount := p.count_eq_paramCount hz hd
  have hUsed (i : Fin (paramCount a z)) : p.coeff i ∈ omissionCoeffs p.steps p.coeff :=
    mem_omissionCoeffs_of_no_down hd i (by rw [hCount]; exact i.isLt)
  let y (i : Fin (paramCount a z)) := p.coeff i
  have hy (i : Fin (paramCount a z)) : IsUnit (y i) :=
    isUnit_iff_ne_zero.mpr (omissionCoeffs_ne_zero p.staysNe (hUsed i))
  have hChart : chartMatrix a z (extendParams y) = p.repr := by
    rw [p.repr_eq_chart hd, chartMatrix_eq hz, chartMatrix_eq hz]
    have hh : shearX a z (extendParams y) = shearX a z p.coeff :=
      shearX_congr a z fun i hi => by simp [extendParams, hi, y]
    rw [hh]
  have hMatch : chartMatrix a z (extendParams x) * 1 = chartMatrix a z (extendParams y) * b := by
    rw [Matrix.mul_one, hChart, he]
  have hEq := chartMatrix_param_eq hz (isUnit_extendParams fun i => (hx i).isUnit)
    (isUnit_extendParams hy) inUpperBorel_one hb hMatch j j.isLt
  simpa [extendParams, j.isLt, y] using hEq

/-- Each original chart value belongs to any submodule containing all omission values of
its descent-free representative. -/
theorem DeodharPath.chart_values_mem {a z : Equiv.Perm (Fin n)} (p : DeodharPath K a z)
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (hd : p.steps.count .down = 0)
    {x : Fin (paramCount a z) → K} (hx : ∀ j, x j ≠ 0)
    {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b)
    (he : chartMatrix a z (extendParams x) = p.repr * b)
    {S : Submodule ℚ V} (hS : ∀ v ∈ chartOmissionValues ν ψ p.steps p.coeff, v ∈ S) :
    ∀ j, ψ (val0 ν (x j)) ∈ S := by
  intro j
  rw [p.chart_coefficient_eq hz hd hx hb he j]
  have hj : j.val < deodharCount p.steps := by rw [p.count_eq_paramCount hz hd]; exact j.isLt
  exact hS _ (List.mem_map.mpr ⟨p.coeff j, mem_omissionCoeffs_of_no_down hd j hj, rfl⟩)

/-- Both incidence chart parameter lists lie in the rational span of the target values. -/
theorem chart_values_in_target_span (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin n)} (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (ha' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v))
    {g : Matrix (Fin n) (Fin n) K}
    (hgl : ∀ i j, i < j → g i j = 0) (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos n => ψ (val0 ν (g e.row e.col))))
    {x : Fin (paramCount (Fin.revPerm * u) (Fin.revPerm * w)) → K}
    {y : Fin (paramCount (Fin.revPerm * v) (Fin.revPerm * w)) → K}
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b)
    (he : g * chartMatrix (Fin.revPerm * v) (Fin.revPerm * w) (extendParams y) =
      chartMatrix (Fin.revPerm * u) (Fin.revPerm * w) (extendParams x) * b) :
    let S := Submodule.span ℚ (Set.range fun e : LowerPos n => ψ (val0 ν (g e.row e.col)))
    (∀ i, ψ (val0 ν (x i)) ∈ S) ∧ (∀ i, ψ (val0 ν (y i)) ∈ S) := by
  cases n with
  | zero =>
    have hz (a : Equiv.Perm (Fin 0)) : Fin.revPerm * w = Fin.revPerm * a := Subsingleton.elim _ _
    have hz₁ : paramCount (Fin.revPerm * u) (Fin.revPerm * w) = 0 :=
      (paramCount_eq ha).trans (by rw [hz u, Nat.sub_self])
    have hz₂ : paramCount (Fin.revPerm * v) (Fin.revPerm * w) = 0 :=
      (paramCount_eq ha').trans (by rw [hz v, Nat.sub_self])
    constructor <;> intro i
    · have hi := i.isLt
      omega
    · have hi := i.isLt
      omega
  | succ m =>
    have hF := inRichardson_chartMatrix ha (isUnit_extendParams fun j => (hx j).isUnit)
    have hG := inRichardson_chartMatrix ha' (isUnit_extendParams fun j => (hy j).isUnit)
    obtain ⟨A⟩ := exists_threeFlagSpan ν ψ hbal hgl hgz hm hi hF hG hb he
    let p := threeFlagValueList ν ψ A.firstPath A.secondPath A.thirdPath A.target.diagonal.val
    have hSpan {v : V} (hv : v ∈ p) :
        v ∈ Submodule.span ℚ
          (Set.range fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col))) := by
      rw [A.span_eq]
      exact Submodule.subset_span (List.mem_iff_get.mp hv)
    exact ⟨A.firstPath.chart_values_mem ν ψ ha A.first_stays hx A.firstRightBorel A.first_eq
      (fun _ h => hSpan (List.mem_append_left _ h)),
      A.secondPath.chart_values_mem ν ψ ha' A.second_stays hy A.secondRightBorel A.second_eq
        (fun _ h => hSpan (List.mem_append_right _ (List.mem_append_left _ h)))⟩

end Counting
