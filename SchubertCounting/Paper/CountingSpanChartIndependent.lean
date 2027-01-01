module

public import SchubertCounting.Paper.CountingSpanChartValues

/-! # The two incidence chart lists are jointly independent -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

omit [DivisionRing K] in
/-- On a descent-free path, the omission list reads the initial segment of the coefficient list. -/
theorem getElem_omissionCoeffs_no_down {s : List DeodharStep} {q : ℕ → K}
    (hd : s.count .down = 0) (i : ℕ) (hi : i < (omissionCoeffs s q).length) :
    (omissionCoeffs s q)[i] = q i := by
  induction s generalizing q i with
  | nil => simp [omissionCoeffs] at hi
  | cons a s ih =>
    cases a with
    | up => exact ih (by simpa using hd) i hi
    | stay =>
      cases i with
      | zero => rfl
      | succ i =>
        have hi' : i < (omissionCoeffs s (fun j => q (j + 1))).length := by
          simpa [omissionCoeffs] using hi
        exact ih (by simpa using hd) i hi'
    | down => simp at hd

omit [Module ℚ V] in
/-- The omission values of a descent-free path agree, in order, with the original chart values. -/
theorem DeodharPath.chart_omission_values {a z : Equiv.Perm (Fin n)} (p : DeodharPath K a z)
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (hd : p.steps.count .down = 0)
    {x : Fin (paramCount a z) → K} (hx : ∀ j, x j ≠ 0)
    {b : Matrix (Fin n) (Fin n) K} (hb : InUpperBorel b)
    (he : chartMatrix a z (extendParams x) = p.repr * b) :
    chartOmissionValues ν ψ p.steps p.coeff = List.ofFn (fun j => ψ (val0 ν (x j))) := by
  refine List.ext_getElem ?_ ?_
  · simpa [chartOmissionValues, length_omissionCoeffs, deodharCount, hd] using
      p.count_eq_paramCount hz hd
  · intro i hi hj
    have hi' : i < (omissionCoeffs p.steps p.coeff).length := by
      simpa only [chartOmissionValues, List.length_map] using hi
    change ((omissionCoeffs p.steps p.coeff).map (fun y => ψ (val0 ν y)))[i]'(by
      simpa only [List.length_map] using hi') = _
    rw [List.getElem_map, getElem_omissionCoeffs_no_down hd, List.getElem_ofFn]
    have hj' : i < paramCount a z := by simpa only [List.length_ofFn] using hj
    rw [p.chart_coefficient_eq hz hd hx hb he ⟨i, hj'⟩]

/-- The first two finite blocks of an independent list form an independent family. -/
private theorem linearIndependent_two_prefixes {d e : ℕ} (f : Fin d → V) (g : Fin e → V)
    (t : List V) (h : LinearIndependent ℚ (List.ofFn f ++ (List.ofFn g ++ t)).get) :
    LinearIndependent ℚ (Sum.elim f g) := by
  let l := List.ofFn f ++ (List.ofFn g ++ t)
  have hl : d + e ≤ l.length := by simp [l]
  let p : (Fin d ⊕ Fin e) → Fin l.length := fun i => Fin.castLE hl (finSumFinEquiv i)
  have hp : Function.Injective p := (Fin.castLE_injective hl).comp finSumFinEquiv.injective
  have he : Sum.elim f g = l.get ∘ p := by
    funext i
    cases i with
    | inl j =>
      change f j = (List.ofFn f ++ (List.ofFn g ++ t))[j.val]
      rw [List.getElem_append_left (by simp), List.getElem_ofFn]
    | inr j =>
      have hj : d + j.val < l.length := by
        simp only [l, List.length_append, List.length_ofFn]
        exact Nat.add_lt_add_left (j.isLt.trans_le (Nat.le_add_right _ _)) d
      change g j = l[d + j.val]'hj
      dsimp only [l]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left]
      rw [List.getElem_append_left (by simp), List.getElem_ofFn]
  rw [he]
  exact h.comp p hp

/-- The two chart lists of a valued incidence are jointly rationally independent. -/
theorem chart_values_jointly_independent (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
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
    LinearIndependent ℚ (Sum.elim (fun i => ψ (val0 ν (x i))) (fun j => ψ (val0 ν (y j)))) := by
  cases n with
  | zero =>
    have hz (a : Equiv.Perm (Fin 0)) : Fin.revPerm * w = Fin.revPerm * a := Subsingleton.elim _ _
    have hz₁ : paramCount (Fin.revPerm * u) (Fin.revPerm * w) = 0 :=
      (paramCount_eq ha).trans (by rw [hz u, Nat.sub_self])
    have hz₂ : paramCount (Fin.revPerm * v) (Fin.revPerm * w) = 0 :=
      (paramCount_eq ha').trans (by rw [hz v, Nat.sub_self])
    have : IsEmpty (Fin (paramCount (Fin.revPerm * u) (Fin.revPerm * w))) :=
      ⟨fun j => by have h := j.isLt; omega⟩
    have : IsEmpty (Fin (paramCount (Fin.revPerm * v) (Fin.revPerm * w))) :=
      ⟨fun j => by have h := j.isLt; omega⟩
    exact linearIndependent_empty_type
  | succ m =>
    have hF := inRichardson_chartMatrix ha (isUnit_extendParams fun j => (hx j).isUnit)
    have hG := inRichardson_chartMatrix ha' (isUnit_extendParams fun j => (hy j).isUnit)
    obtain ⟨A⟩ := exists_threeFlagSpan ν ψ hbal hgl hgz hm hi hF hG hb he
    let p := threeFlagValueList ν ψ A.firstPath A.secondPath A.thirdPath A.target.diagonal.val
    have h : LinearIndependent ℚ p.get := A.independent
    have hFirst := A.firstPath.chart_omission_values ν ψ ha A.first_stays hx A.firstRightBorel
      A.first_eq
    have hSecond := A.secondPath.chart_omission_values ν ψ ha' A.second_stays hy A.secondRightBorel
      A.second_eq
    let f (i : Fin (paramCount (Fin.revPerm * u) (Fin.revPerm * w))) := ψ (val0 ν (x i))
    let g' (i : Fin (paramCount (Fin.revPerm * v) (Fin.revPerm * w))) := ψ (val0 ν (y i))
    let t := chartOmissionValues ν ψ A.thirdPath.steps A.thirdPath.coeff ++
      List.ofFn (fun j => ψ (val0 ν (A.target.diagonal.val j j)))
    have hp : p = List.ofFn f ++ (List.ofFn g' ++ t) :=
      congrArg₂ List.append hFirst (congrArg₂ List.append hSecond rfl)
    rw [hp] at h
    exact linearIndependent_two_prefixes f g' t h

end Counting
