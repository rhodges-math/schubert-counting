module

public import SchubertCounting.Paper.CountingSpanChartForm
public import SchubertCounting.Paper.CountingSpanDimension
public import SchubertCounting.Paper.CountingFormulaDimension

/-! # The dimension calculation for the three lists of flag values -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The three lists of omission values followed by the opposite diagonal values. -/
noncomputable def threeFlagValueList (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin n)}
    (F : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * w))
    (G : DeodharPath K (Fin.revPerm * v) (Fin.revPerm * w))
    (H : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * v)))
    (Λ : Matrix (Fin n) (Fin n) K) : List V :=
  chartOmissionValues ν ψ F.steps F.coeff ++
    (chartOmissionValues ν ψ G.steps G.coeff ++
      (chartOmissionValues ν ψ H.steps H.coeff ++ List.ofFn (fun j => ψ (val0 ν (Λ j j)))))

/-- The reversing permutation squared is the identity. -/
theorem revPerm_mul_revPerm : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 :=
  Equiv.ext (fun i => Fin.rev_rev i)

omit [Module ℚ V] in
/-- Every descent subtracts two from the maximum number of values in the three lists. -/
theorem threeFlagValueList_length (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin n)}
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (F : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * w))
    (G : DeodharPath K (Fin.revPerm * v) (Fin.revPerm * w))
    (H : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * v)))
    (Λ : Matrix (Fin n) (Fin n) K) :
    (threeFlagValueList ν ψ F G H Λ).length +
      2 * (F.steps.count .down + G.steps.count .down + H.steps.count .down) = numLower n := by
  have hF := F.omissions_add_descents
  have hG := G.omissions_add_descents
  have hH := H.omissions_add_descents
  have he : Fin.revPerm * (Fin.revPerm * v) = v := by rw [← mul_assoc, revPerm_mul_revPerm, one_mul]
  rw [congrArg (permutationCoxeterSystem n).length he] at hH
  have hu := length_rev_mul_add u
  have hv := length_rev_mul_add v
  have hw := length_rev_mul_add w
  simp only [threeFlagValueList, chartOmissionValues, List.length_append, List.length_map,
    List.length_ofFn, numLower_eq]
  omega

/-- Containing the whole independent target forces the maximum number of values, so the three
charts have no descents and their values are a basis of the target value space. -/
theorem threeFlagValueList_dimension (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin n)}
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (F : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * w))
    (G : DeodharPath K (Fin.revPerm * v) (Fin.revPerm * w))
    (H : DeodharPath K (Fin.revPerm * u) (Fin.revPerm * (Fin.revPerm * v)))
    (Λ : Matrix (Fin n) (Fin n) K) (ω : LowerPos n → V) (hω : LinearIndependent ℚ ω)
    (hmem : ∀ e, ω e ∈ Submodule.span ℚ (Set.range (threeFlagValueList ν ψ F G H Λ).get)) :
    F.steps.count .down = 0 ∧ G.steps.count .down = 0 ∧ H.steps.count .down = 0 ∧
      LinearIndependent ℚ (threeFlagValueList ν ψ F G H Λ).get ∧
      Submodule.span ℚ (Set.range ω) =
        Submodule.span ℚ (Set.range (threeFlagValueList ν ψ F G H Λ).get) := by
  have hn := threeFlagValueList_length ν ψ hbal F G H Λ
  have hcard : Fintype.card (Fin (threeFlagValueList ν ψ F G H Λ).length) ≤
      Fintype.card (LowerPos n) := by
    rw [Fintype.card_fin]
    exact (Nat.le_add_right _ _).trans_eq hn
  obtain ⟨hcard', hi, hs⟩ := span_eq_of_containing_independent hω hcard hmem
  rw [Fintype.card_fin] at hcard'
  change (threeFlagValueList ν ψ F G H Λ).length = numLower n at hcard'
  exact ⟨by omega, by omega, by omega, hi, hs⟩

end Counting
