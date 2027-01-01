module

public import SchubertCounting.Paper.CountingGenericCount
public import SchubertCounting.Paper.CountingSpanChartValueSpan
public import SchubertCounting.Paper.CountingFormulaUnique
public import Mathlib.Algebra.Order.Group.Equiv

/-! # Chart solutions at an arbitrary lexicographically valued target -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SchubertIntersections SeriesFields IterPuiseux

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a" => (Fin.revPerm * u)
local notation "aRight" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "ℓ" => (numParams a aRight z)

variable (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
  {ω : LowerPos n → Fin b → ℚ} {g : Matrix (Fin n) (Fin n) (IterPuiseux b)}

include hbal

/-- Independent lower values suffice for the flag-pair count, even when the target
itself is obtained by a change of reference flags. -/
theorem solutionClasses_of_valuedTarget (hg : IsValuedTarget ω g) (hω : LinearIndependent ℚ ω) :
    SolutionClasses a aRight z g (schubertCoefficient u v w) := by
  obtain ⟨k, hk, hCount⟩ := complexGeneralCount u v w hbal
  have hi : LinearIndependent ℚ (fun e : LowerPos n => valVec b (g e.row e.col)) := by
    rw [show (fun e : LowerPos n => valVec b (g e.row e.col)) = ω from
      funext fun e => (hg.2 e).2]
    exact hω
  obtain ⟨f, _, h⟩ := IterPuiseux.transfer b k hk (fun e : LowerPos n => g e.row e.col)
    (fun e => (hg.2 e).1) hi
  have hAlg : AlgebraicIndependent k (fun e : LowerPos n => (g.map f) e.row e.col) := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    exact h p hne hp
  have hl (i j : Fin n) (hij : i < j) : (g.map f) i j = 0 := by simp [hg.1 i j hij]
  have hBack := solutionClasses_map f.symm (hCount _ hl hAlg)
  rwa [map_symm_map] at hBack

/-- The same count covers both open charts when the Bruhat comparisons hold. -/
theorem pairCount_of_valuedTarget (hg : IsValuedTarget ω g) (hω : LinearIndependent ℚ ω)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    PairCount a aRight z g (schubertCoefficient u v w) := by
  have ha := bruhatLE_rev_mul_iff.mpr hu
  have ha' := bruhatLE_rev_mul_iff.mpr hv
  have hd := card_allowedPos_add_numParams u v w hbal ha ha'
  have hVals : (fun e : LowerPos n => valVec b (g e.row e.col)) = ω :=
    funext fun e => (hg.2 e).2
  have hAlg : AlgebraicIndependent ℂ (fun e : LowerPos n => g e.row e.col) :=
    IterPuiseux.algebraicIndependent_of_valVec b _ (fun e => (hg.2 e).1) (hVals.symm ▸ hω)
  exact ⟨solutionClasses_of_valuedTarget u v w hbal hg hω,
    fun _ _ h => pairSolution_mem_charts ha ha' hd hg.1 hAlg h⟩

/-- The chart values at any solution of an independent Monge target are independent. -/
theorem chartSolution_values_independent_target
    (hg : IsValuedTarget ω g) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z aRight)
    {q : Fin ℓ → IterPuiseux b} (hq : ChartSolution a aRight z g q) :
    LinearIndependent ℚ (fun i => valVec b (q i)) := by
  let ψ := (ofLexAddEquiv (Fin b → ℚ)).toAddMonoidHom
  have hVal (e : LowerPos n) : val0 (val b) (g e.row e.col) = toLex (ω e) := by
    rw [val0, val_of_ne_zero b (hg.2 e).1, (hg.2 e).2]
    rfl
  have hMonge : IsStrictMongeValue (fun e : LowerPos n => val0 (val b) (g e.row e.col)) := by
    intro i k j l hjl hli hik
    simp only [hVal]
    exact hm i j k l hjl hli hik
  have hTarget : (fun e : LowerPos n => ψ (val0 (val b) (g e.row e.col))) = ω := by
    funext e
    rw [hVal]
    rfl
  have h := (chartSolution_valueSpan (val b) ψ hbal ha ha' hg.1
    (fun i j hj => (hg.2 (LowerPos.mk i j hj)).1) hMonge (hTarget.symm ▸ hω) hq).1
  have hParam : (fun i => ψ (val0 (val b) (q i))) = fun i => valVec b (q i) := by
    funext i
    rw [val0, val_of_ne_zero b (hq.1 i)]
    rfl
  rwa [hParam] at h

/-- A chart solution of an arbitrary independent Monge target has a unique label. -/
theorem chartSolution_unique_label_of_target
    (hg : IsValuedTarget ω g) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z aRight)
    {q : Fin ℓ → IterPuiseux b} (hq : ChartSolution a aRight z g q) :
    ∃! L, L ∈ consistentLabels a aRight z ω ∧ ∀ i, valVec b (q i) = L.values ω i :=
  existsUnique_labelAt ha ha' hg hω (card_allowedPos_add_numParams u v w hbal ha ha') hq
    (chartSolution_values_independent_target u v w hbal hg hω hm ha ha' hq)

end Counting
