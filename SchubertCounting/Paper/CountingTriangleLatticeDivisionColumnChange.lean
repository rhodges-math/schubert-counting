module

public import SchubertCounting.Paper.CountingTriangleLatticeDivisionCompatibility

/-! # Column changes along the reversing row word over a valued division ring -/

@[expose] public section

namespace Counting

open scoped TensorProduct

variable {m : ℕ} {D Γ V : Type*} [DivisionRing D] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The full pivot edge costs agree along both paths of an adjacent row–column square. -/
theorem divisionRing_row_column_local_cost (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (i j : Fin m) :
    let s := adjSwap (n := m + 1) i
    let A' := A * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    let a := divisionRingOrderedPivotValues ν ψ A 1
    let b := divisionRingOrderedPivotValues ν ψ A s
    let a' := divisionRingOrderedPivotValues ν ψ A' 1
    let b' := divisionRingOrderedPivotValues ν ψ A' s
    pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' := by
  intro s A' a b a' b'
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  obtain ⟨F, _⟩ := exists_lowerBruhatForm_gaussian A
  obtain ⟨G, _⟩ := exists_lowerBruhatForm_gaussian A'
  have hF : ∀ k, k ≠ l → k ≠ r → b k = a k :=
    (F.divisionRing_row_exchange_withTop ν ψ i).1
  have hG : ∀ k, k ≠ l → k ≠ r → b' k = a' k :=
    (G.divisionRing_row_exchange_withTop ν ψ i).1
  apply pivotStepCost_square_of_pair (letterLeft_ne_letterRight (n := m + 1) i)
    a b a' b' (fun k hl hr => ⟨hF k hl hr, hG k hl hr⟩)
  apply pivotSquare_cost
  rcases divisionRing_compatible_exchanges ν ψ A i j with ⟨α, hα, hα'⟩ | h
  · cases α with
    | top =>
      exact .inl ⟨by simpa only [pivotReflectWithTop_top] using hα.symm,
        by simpa only [pivotReflectWithTop_top] using hα'.symm⟩
    | coe α =>
      exact .inr (.inl ⟨ψ α, by simpa only [pivotReflectWithTop_coe] using hα,
        by simpa only [pivotReflectWithTop_coe] using hα'⟩)
  · exact .inr (.inr h)

/-- The two routes across a local square of column and row exchanges have the same cost. -/
theorem divisionRing_ordered_local_square (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (π : Equiv.Perm (Fin (m + 1))) (i j : Fin m) :
    let A' := A * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    let π' := π * adjSwap (n := m + 1) i
    let a := divisionRingOrderedPivotValues ν ψ A π
    let b := divisionRingOrderedPivotValues ν ψ A π'
    let a' := divisionRingOrderedPivotValues ν ψ A' π
    let b' := divisionRingOrderedPivotValues ν ψ A' π'
    pivotStepCost a b + pivotStepCost b b' = pivotStepCost a a' + pivotStepCost a' b' := by
  intro A' π' a b a' b'
  let B := (permMatrixUnit D (m + 1) π)⁻¹ * A
  let s := adjSwap (n := m + 1) i
  let Q := permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
  have hTransport (C : U) (σ : Equiv.Perm (Fin (m + 1))) :
      divisionRingOrderedPivotValues ν ψ C (π * σ) =
        divisionRingOrderedPivotValues ν ψ ((permMatrixUnit D (m + 1) π)⁻¹ * C) σ ∘ π.symm := by
    rw [divisionRingOrderedPivotValues_perm_left]
    funext k
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hOne (C : U) :
      divisionRingOrderedPivotValues ν ψ C π =
        divisionRingOrderedPivotValues ν ψ ((permMatrixUnit D (m + 1) π)⁻¹ * C) 1 ∘ π.symm := by
    simpa only [mul_one] using hTransport C 1
  have hProduct : (permMatrixUnit D (m + 1) π)⁻¹ * A' = B * Q := by
    simp only [A', B, Q, mul_assoc]
  change pivotStepCost (divisionRingOrderedPivotValues ν ψ A π)
      (divisionRingOrderedPivotValues ν ψ A (π * s)) +
    pivotStepCost (divisionRingOrderedPivotValues ν ψ A (π * s))
      (divisionRingOrderedPivotValues ν ψ A' (π * s)) =
    pivotStepCost (divisionRingOrderedPivotValues ν ψ A π)
      (divisionRingOrderedPivotValues ν ψ A' π) +
    pivotStepCost (divisionRingOrderedPivotValues ν ψ A' π)
      (divisionRingOrderedPivotValues ν ψ A' (π * s))
  rw [hTransport A s, hTransport A' s, hOne A, hOne A', hProduct]
  simp only [pivotStepCost_comp]
  exact divisionRing_row_column_local_cost ν ψ B i j

/-- The sum of the pivot edge tensor contributions for a word of adjacent row swaps. -/
noncomputable def divisionRingExchangeTensorAlong (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (word : List (Fin m)) : V ⊗[ℚ] V :=
  ∑ i ∈ Finset.range word.length,
    pivotStepCost (divisionRingOrderedPivotValues ν ψ A (wordPerm (n := m + 1) (word.take i)))
      (divisionRingOrderedPivotValues ν ψ A (wordPerm (word.take (i + 1))))

/-- The local column changes telescope along an arbitrary word of adjacent row swaps. -/
theorem divisionRing_column_change_along (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (j : Fin m) (word : List (Fin m)) :
    let A' := A * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    divisionRingExchangeTensorAlong ν ψ A' word - divisionRingExchangeTensorAlong ν ψ A word =
      pivotStepCost (divisionRingOrderedPivotValues ν ψ A (wordPerm (n := m + 1) word))
        (divisionRingOrderedPivotValues ν ψ A' (wordPerm (n := m + 1) word)) -
      pivotStepCost (divisionRingOrderedPivotValues ν ψ A 1)
        (divisionRingOrderedPivotValues ν ψ A' 1) := by
  intro A'
  let ρ := fun i => wordPerm (n := m + 1) (word.take i)
  have hstep (i) (hi : i < word.length) : ρ (i + 1) = ρ i * adjSwap (n := m + 1) word[i] := by
    change wordPerm (n := m + 1) (word.take (i + 1)) = wordPerm (n := m + 1) (word.take i) * _
    rw [List.take_succ_eq_append_getElem hi, wordPerm_append, wordPerm_singleton]
  have h := column_change_telescoping (r := word.length)
    (fun i => divisionRingOrderedPivotValues ν ψ A (ρ i))
    (fun i => divisionRingOrderedPivotValues ν ψ A' (ρ i))
    (fun i hi => by rw [hstep i hi]; exact divisionRing_ordered_local_square ν ψ A (ρ i) word[i] j)
  have hρ₀ : ρ 0 = 1 := rfl
  have hρend : ρ word.length = wordPerm (n := m + 1) word := by
    change wordPerm (n := m + 1) (word.take word.length) = wordPerm (n := m + 1) word
    rw [List.take_length]
  rw [hρ₀, hρend] at h
  exact h

private theorem wordPerm_reverse_eq_inv {n : ℕ} (word : List (Fin (n - 1))) :
    wordPerm word.reverse = (wordPerm word)⁻¹ := by
  induction word with
  | nil => simp [wordPerm]
  | cons i word ih =>
    rw [List.reverse_cons, wordPerm_append, wordPerm_singleton, ih]
    change (wordPerm word)⁻¹ * adjSwap i = (adjSwap i * wordPerm word)⁻¹
    rw [_root_.mul_inv_rev, adjSwap, Equiv.swap_inv]

/-- The paper's exchange tensor reads the displayed reversing word from right to left. -/
noncomputable def divisionRingExchangeTensor (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) : V ⊗[ℚ] V :=
  divisionRingExchangeTensorAlong ν ψ A
    (insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))).reverse

/-- An adjacent column exchange changes the exchange tensor by the reverse-order
edge contribution minus the identity-order edge contribution. -/
theorem divisionRing_matrix_column_change (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (j : Fin m) :
    let A' := A * permMatrixUnit D (m + 1) (adjSwap (n := m + 1) j)
    divisionRingExchangeTensor ν ψ A' - divisionRingExchangeTensor ν ψ A =
      pivotStepCost (divisionRingOrderedPivotValues ν ψ A Fin.revPerm)
        (divisionRingOrderedPivotValues ν ψ A' Fin.revPerm) -
      pivotStepCost (divisionRingOrderedPivotValues ν ψ A 1)
        (divisionRingOrderedPivotValues ν ψ A' 1) := by
  have h := divisionRing_column_change_along ν ψ A j
    (insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))).reverse
  rw [wordPerm_reverse_eq_inv, wordPerm_insertionWord] at h
  exact h

end Counting
