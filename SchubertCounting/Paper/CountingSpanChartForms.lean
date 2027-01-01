module

public import SchubertCounting.Paper.CountingSpanChartForm
public import SchubertCounting.Paper.CountingSpanChartLower
public import SchubertCounting.Paper.CountingSpanChartWordLists

/-! # The two lifted forms of a chart word -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA
open scoped TensorProduct

variable {m : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- Along a reduced word the upper forms have an integral diagonal and triangular tensor
on exactly the list of omissions. -/
theorem chartUpperForm_reduced (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {w : List (Fin m)} {s : List DeodharStep} {q : ℕ → K}
    (hred : (permutationCoxeterSystem (m + 1)).IsReduced w)
    (hlen : s.length = w.length) (hnz : DeodharStayNonzero s q) :
    Nonempty (ChartUpperForm ν ψ (wordPerm (n := m + 1) w)
      (chartOmissionValues ν ψ s q) (deodharProdUnit w s q) (rowDeodharLift ν ψ w s q)) := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    have hs : s = [] := List.length_eq_zero_iff.mp hlen
    subst s
    exact ⟨ChartUpperForm.empty ν ψ⟩
  | append_singleton w i ih =>
    induction s using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton s a _ =>
      have hs : s.length = w.length := by simpa using hlen
      have ⟨hw, hasc⟩ := chartReduced_snoc hred
      have ⟨hnz', hnz''⟩ := (deodharStayNonzero_append_iff s [a] q).mp hnz
      have ha : a = .stay → q (deodharCount s) ≠ 0 := by
        rintro rfl
        simpa [DeodharStayNonzero] using hnz''
      obtain ⟨F⟩ := ih hw hs hnz'
      have hM : deodharProdUnit (w ++ [i]) (s ++ [a]) q =
          deodharProdUnit w s q * deodharLetterUnit i a (q (deodharCount s)) := by
        unfold deodharProdUnit
        rw [deodharWordProduct_append deodharLetterUnit hs]
        cases a <;> simp [deodharWordProduct]
      have hL : rowDeodharLift ν ψ (w ++ [i]) (s ++ [a]) q =
          rowDeodharLift ν ψ w s q * rowDeodharLetter ν ψ i a (q (deodharCount s)) := by
        unfold rowDeodharLift
        rw [deodharWordProduct_append (rowDeodharLetter ν ψ) hs]
        cases a <;> simp [deodharWordProduct]
      have hV : chartOmissionValues ν ψ (s ++ [a]) q =
          chartOmissionValues ν ψ s q ++
            chartOmissionValues ν ψ [a] (fun _ => q (deodharCount s)) := by
        rw [chartOmissionValues, omissionCoeffs_append, List.map_append]
        cases a <;> simp [chartOmissionValues, omissionCoeffs]
      rw [wordPerm_append, wordPerm_singleton, hM, hL, hV]
      exact F.appendLetter i hasc a (q (deodharCount s)) ha

/-- The lower description of a Richardson chart agrees with the upper description up to its
triangular omission tensor. -/
theorem DeodharPath.upper_form (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {a z : Equiv.Perm (Fin (m + 1))} (p : DeodharPath K a z) :
    Nonempty (ChartUpperForm ν ψ a (chartOmissionValues ν ψ p.steps p.coeff)
      (deodharProdUnit (m := m) (insertionWord a) p.steps p.coeff)
      (rowLowerLift ν ψ (deodharLowerUnit (m := m) 1 (insertionWord a) p.steps p.coeff) *
        rowPermutationLift ν ψ m z)) := by
  have h := chartUpperForm_reduced (m := m) ν ψ (isReduced_insertionWord a) p.steps_length p.staysNe
  rw [wordPerm_insertionWord, rowDeodharLift_lower_one ν ψ p.valid p.coeff, p.selected] at h
  exact h

end Counting
