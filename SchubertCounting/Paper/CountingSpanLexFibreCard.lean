module

public import SchubertCounting.Paper.CountingSpanLexFibreBound
public import SchubertCounting.Paper.CountingSpanLexFibreTransfer
public import SchubertCounting.Paper.CountingSpanFormulaReal
public import Mathlib.Algebra.Order.Group.Equiv

/-! # Every lexicographic label fiber attains its determinant bound -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA SchubertIntersections SeriesFields IterPuiseux Matrix

variable {n b : ℕ}

/-- The geometric chart count is independent of the lexicographic realization. Each
lexicographic label fiber has the determinant upper bound, so equality of the total
with the sum of those bounds gives equality for every label. -/
theorem card_lexLabelSolutions_eq (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    {L : Label n (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w))}
    (hL : L.IsLabel (Fin.revPerm * w))
    (hA : IsConsistent (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω L) :
    Nat.card {q // ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)
      (valuedTarget ω) q ∧ ∀ i, valVec b (q i) = L.values ω i} = L.weight := by
  classical
  let a := Fin.revPerm * u
  let a' := Fin.revPerm * v
  let z := Fin.revPerm * w
  let T := valuedTarget ω
  let S := {q // ChartSolution a a' z T q}
  let J := ↥(consistentLabels a a' z ω)
  have ha : (permutationCoxeterSystem n).BruhatLE z a := bruhatLE_rev_mul_iff.mpr hu
  have ha' : (permutationCoxeterSystem n).BruhatLE z a' := bruhatLE_rev_mul_iff.mpr hv
  have hd : Fintype.card (AllowedPos z) + numParams a a' z = numLower n :=
    card_allowedPos_add_numParams u v w hbal ha ha'
  have hf :=
    finite_chartSolution_of_solutionClasses ha ha' (geometricGenericTarget_count u v w hbal)
  let E := genericLexChartEquiv ha ha' hf ω hω
  let _ : Finite S := Finite.of_injective E.symm E.symm.injective
  obtain ⟨δ, -, hδ, hM, -, -⟩ := exists_realLabelPriority (a := a) (a' := a') (z := z) ω hm
  have hi : LinearIndependent ℚ (realPriority δ b ∘ ω) :=
    hω.map' _ (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have hTotal : Nat.card S = formulaSum a a' z ω :=
    (Nat.card_congr E).symm.trans ((genericTarget_card_chartSolution u v w hbal ha ha'
      hi hM).trans (schubertCoefficient_eq_formulaSum_real u v w hbal hu hv ω hω hm))
  have hT := isValuedTarget_valuedTarget ω
  let ψ := (ofLexAddEquiv (Fin b → ℚ)).toAddMonoidHom
  have hValue (e : LowerPos n) :
      val0 (val b) (T e.row e.col) = toLex (ω e) := by
    rw [val0, val_of_ne_zero b (hT.2 e).1, (hT.2 e).2]
    rfl
  have hMonge : IsStrictMongeValue (fun e : LowerPos n => val0 (val b) (T e.row e.col)) := by
    intro i k j l hjl hli hik
    simp only [hValue]
    exact hm i j k l hjl hli hik
  have hIndT : LinearIndependent ℚ (fun e : LowerPos n => ψ (val0 (val b) (T e.row e.col))) := by
    have he : (fun e : LowerPos n => ψ (val0 (val b) (T e.row e.col))) = ω := by
      funext e
      rw [hValue]
      rfl
    rwa [he]
  have hInd (q : S) : LinearIndependent ℚ (fun i => valVec b (q.val i)) := by
    have h := (chartSolution_valueSpan (val b) ψ hbal ha ha' hT.1
      (fun i j h => (hT.2 (LowerPos.mk i j h)).1) hMonge hIndT q.property).1
    have he : (fun i => ψ (val0 (val b) (q.val i))) = fun i => valVec b (q.val i) := by
      funext i
      rw [val0, val_of_ne_zero b (q.property.1 i)]
      rfl
    rwa [he] at h
  have hUnique (q : S) := existsUnique_labelAt ha ha' hT hω hd q.property (hInd q)
  have hEx (q : S) : ∃ L' : J, ∀ i, valVec b (q.val i) = L'.val.values ω i := by
    obtain ⟨L', ⟨hL', hValues⟩, -⟩ := hUnique q
    exact ⟨⟨L', hL'⟩, hValues⟩
  choose lab hLab using hEx
  have hLab' (q : S) (L' : J) :
      lab q = L' ↔ ∀ i, valVec b (q.val i) = L'.val.values ω i := by
    constructor
    · rintro rfl
      exact hLab q
    · intro hV
      obtain ⟨P, -, hP⟩ := hUnique q
      exact Subtype.ext ((hP (lab q).val ⟨(lab q).property, hLab q⟩).trans
        (hP L'.val ⟨L'.property, hV⟩).symm)
  let G (L' : J) :
      {q // lab q = L'} ≃
        {q // ChartSolution a a' z T q ∧ ∀ i, valVec b (q i) = L'.val.values ω i} :=
    { toFun := fun q => ⟨q.val.val, q.val.property, (hLab' q.val L').mp q.property⟩
      invFun := fun q => ⟨⟨q.val, q.property.1⟩, (hLab' _ L').mpr q.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLe (L' : J) : Nat.card {q // lab q = L'} ≤ L'.val.weight := by
    obtain ⟨hL', hA'⟩ := (mem_consistentLabels a a' z ω).mp L'.property
    rw [Nat.card_congr (G L')]
    exact card_lexLabelSolutions_le hL' hA' hT ha ha' hω
  have hFin (L' : J) : Finite {q // lab q = L'} := Subtype.finite
  have hSum : ∑ L' : J, Nat.card {q // lab q = L'} = ∑ L' : J, L'.val.weight := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv lab)
    rw [Nat.card_sigma] at h
    exact h.trans (hTotal.trans (Finset.sum_coe_sort _ _).symm)
  have hEq (L' : J) : Nat.card {q // lab q = L'} = L'.val.weight := by
    apply le_antisymm (hLe L')
    by_contra! hlt
    have h : (∑ j : J, Nat.card {q // lab q = j}) < ∑ j : J, j.val.weight :=
      Finset.sum_lt_sum (fun j _ => hLe j) ⟨L', Finset.mem_univ _, hlt⟩
    rw [hSum] at h
    exact lt_irrefl _ h
  let L' : J := ⟨L, (mem_consistentLabels a a' z ω).mpr ⟨hL, hA⟩⟩
  exact (Nat.card_congr (G L')).symm.trans (hEq L')

end Counting
