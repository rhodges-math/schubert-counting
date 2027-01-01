module

public import SchubertCounting.Paper.CountingSpanPivotSum
public import SchubertCounting.Paper.CountingSpanSwapTensor

/-! # The three-row braid for the tensor correction -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {ι K Γ V : Type*} [LinearOrder ι] [Fintype ι] [DivisionRing K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The tensor added when exchanging the next two rows relative to their predecessors. -/
noncomputable def rowPairTensor (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (W : Submodule K (ι → K)) (r s : ι → K) : V ⊗[ℚ] V :=
  rowSwapTensor (ψ (rowPivotValue ν W r)) (ψ (rowPivotValue ν W s)) (ψ (rowPairDefect ν W r s))

/-- The next pivot is its original value plus the pair correction. -/
theorem rowPivotValue_adjoin (ν : AddValuation K (WithTop Γ)) (W : Submodule K (ι → K))
    (r s : ι → K) :
    rowPivotValue ν (W ⊔ Submodule.span K {r}) s =
      rowPivotValue ν W s + rowPairDefect ν W r s := by
  unfold rowPairDefect
  abel

/-- The correction for a pair preceded by a third row is determined by the total pivot sum. -/
theorem rowPairDefect_after_first (ν : AddValuation K (WithTop Γ)) (W : Submodule K (ι → K))
    (r s t : ι → K) :
    rowPairDefect ν (W ⊔ Submodule.span K {r}) s t = rowPivotSum ν W [r, s, t] -
      rowPivotValue ν W r - rowPivotValue ν W s - rowPivotValue ν W t -
      rowPairDefect ν W r s - rowPairDefect ν W r t := by
  simp only [rowPairDefect, rowPivotSum]
  abel

/-- The three exchanges of either braid order add the same tensor for independent rows. -/
theorem rowPairTensor_braid (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {W : Submodule K (ι → K)} {r s t : ι → K} (hi : IndependentRows W [r, s, t]) :
    rowPairTensor ν ψ W r s + rowPairTensor ν ψ (W ⊔ Submodule.span K {s}) r t +
      rowPairTensor ν ψ W s t =
      rowPairTensor ν ψ (W ⊔ Submodule.span K {r}) s t + rowPairTensor ν ψ W r t +
        rowPairTensor ν ψ (W ⊔ Submodule.span K {t}) r s := by
  have pS : [r, s, t].Perm [s, r, t] := .swap _ _ _
  have pR : [r, s, t].Perm [r, t, s] := .cons r (.swap _ _ _)
  have pT : [r, s, t].Perm [t, r, s] := pR.trans (.swap _ _ _)
  obtain ⟨hiS, hsumS⟩ := rowPivotSum_perm ν pS hi
  obtain ⟨hiR, _⟩ := rowPivotSum_perm ν pR hi
  obtain ⟨hiT, hsumT⟩ := rowPivotSum_perm ν pT hi
  have hr := hi.1
  have hs := hiS.1
  have ht := hiT.1
  have hrs := hi.2.1
  have hsr := hiS.2.1
  have hrt := hiR.2.1
  have htr := hiT.2.1
  have hst : t ∉ W ⊔ Submodule.span K {s} := fun h => hiS.2.2.1 (Submodule.mem_sup_left h)
  have hts : s ∉ W ⊔ Submodule.span K {t} := fun h => hiT.2.2.1 (Submodule.mem_sup_left h)
  have hRS := rowPairDefect_comm ν hr hs hrs hsr
  have hRT := rowPairDefect_comm ν hr ht hrt htr
  have hST := rowPairDefect_comm ν hs ht hst hts
  let x := rowPairDefect ν W r s
  let y := rowPairDefect ν W r t
  let z := rowPairDefect ν W s t
  let d := rowPivotSum ν W [r, s, t] - rowPivotValue ν W r - rowPivotValue ν W s -
    rowPivotValue ν W t - x - y - z
  have eX : rowPairDefect ν (W ⊔ Submodule.span K {t}) r s = x + d := by
    rw [rowPairDefect_after_first, ← hsumT, ← hRT, ← hST]
    dsimp [x, y, z, d]
    abel
  have eY : rowPairDefect ν (W ⊔ Submodule.span K {s}) r t = y + d := by
    rw [rowPairDefect_after_first, ← hsumS, ← hRS]
    dsimp [x, y, z, d]
    abel
  have eZ : rowPairDefect ν (W ⊔ Submodule.span K {r}) s t = z + d := by
    rw [rowPairDefect_after_first]
    dsimp [x, y, z, d]
    abel
  have he : ψ x = ψ y ∨ ψ y = ψ z ∨ ψ z = ψ x := by
    rcases rowPairDefect_two_eq ν hr hs ht hrs hrt hst with h | h | h
    · exact Or.inr (Or.inr (congrArg ψ h.symm))
    · exact Or.inr (Or.inl (congrArg ψ h.symm))
    · exact Or.inl (congrArg ψ h.symm)
  simp only [rowPairTensor, rowPivotValue_adjoin, ← hRS, ← hRT, ← hST, eX, eY, eZ, map_add]
  exact rowSwapTensor_braid (ψ (rowPivotValue ν W r)) (ψ (rowPivotValue ν W s))
    (ψ (rowPivotValue ν W t)) (ψ x) (ψ y) (ψ z) (ψ d) he

end Counting
