module

public import SchubertCounting.SkewFields.FullFree
public import SchubertCounting.SkewFields.CanonicalArith

/-! # The least primary value

In a full canonical representation for `≺`, the first state `j` with `βⱼ ≠ 0` gives the least
word of the support; its coefficient is `βⱼ`, and its primary value `ρ(pⱼ)` is the least primary
value of the support, which is also `min {ρ(pᵢ) | βᵢ ≠ 0}`
(`SkewFields.IsFullCanon.leastPrimary`). With no such state the function vanishes.
-/

@[expose] public section

namespace SkewFields

open Matrix

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (a : ι → ℤ)

/-- The group order refines the primary value. -/
theorem rho_le_of_le {g h : CostGroup ι a} (hgh : g ≤ h) :
    rho a (CostGroup.toFreeGroup g) ≤ rho a (CostGroup.toFreeGroup h) := by
  rcases hgh.lt_or_eq with hlt | rfl
  · rcases (CostGroup.lt_iff g h).1 hlt with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  · exact le_rfl

/-- `≺` refines the primary value. -/
theorem rho_le_of_wordPrec {u v : List (ι × Bool)} (h : u = v ∨ wordPrec a u v) :
    rho a (FreeGroup.mk u) ≤ rho a (FreeGroup.mk v) := by
  rcases h with rfl | h
  · exact le_rfl
  · have := rho_le_of_le a (wordProd_le_of_wordLt h)
    rwa [wordProd_freeLetter, wordProd_freeLetter] at this

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

/-- **The least primary value**: the first state `j` with `βⱼ ≠ 0` has coefficient `f(pⱼ) = βⱼ`, the
least word of the support, and the least primary value, which is the minimum of `ρ(pᵢ)` over
`βᵢ ≠ 0`. -/
theorem IsFullCanon.leastPrimary {f : List (ι × Bool) → K} {p : Fin n → List (ι × Bool)}
    {α β : Fin n → K} {M : ι × Bool → Matrix (Fin n) (Fin n) K}
    (h : IsFullCanon f (wordPrec a) p α M β)
    (hwf : WellFounded fun p q => (fun s => f (p ++ s)) ≠ 0 ∧ wordPrec a p q) {j : Fin n}
    (hj : firstTerm β = some j) :
    f (p j) = β j ∧ β j ≠ 0 ∧ (∀ w, f w ≠ 0 → p j = w ∨ wordPrec a (p j) w) ∧
      (∀ w, f w ≠ 0 → rho a (FreeGroup.mk (p j)) ≤ rho a (FreeGroup.mk w)) ∧
      ∀ i, β i ≠ 0 → rho a (FreeGroup.mk (p j)) ≤ rho a (FreeGroup.mk (p i)) := by
  obtain ⟨h1, h2, h3⟩ := h.firstTerm_spec hwf hj
  have h4 : ∀ w, f w ≠ 0 → rho a (FreeGroup.mk (p j)) ≤ rho a (FreeGroup.mk w) :=
    fun w hw => rho_le_of_wordPrec a (h3 w hw)
  exact ⟨h1, h2, h3, h4, fun i hi => h4 (p i) (by rw [← h.term i]; exact hi)⟩

end SkewFields
