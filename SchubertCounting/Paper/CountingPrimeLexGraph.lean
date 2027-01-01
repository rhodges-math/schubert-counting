module

public import SchubertCounting.Paper.CountingTensorGaussCost
public import SchubertCounting.Paper.CountingCharTwoScalarTest
public import SchubertCounting.Paper.CountingGaussTransferPriority

/-! # Lexicographic scalar graph tests over prime fields -/

@[expose] public section

namespace Counting

open MvPolynomial Finset GaussSeries

variable {α σ ι : Type*} {b : ℕ}

/-- The lexicographic minimum of the cost vectors of a nonempty finite set. -/
noncomputable def lexMinimum (s : Finset α) (hs : s.Nonempty)
    (cost : α → Fin b → ℚ) : Fin b → ℚ := ofLex (s.inf' hs (toLex ∘ cost))

private theorem priority_minimum (δ : ℝ) (s : Finset α) (hs : s.Nonempty)
    (cost : α → Fin b → ℚ)
    (hcmp : ∀ m ∈ s, ∀ n ∈ s, toLex (cost m) < toLex (cost n) →
      realPriority δ b (cost m) < realPriority δ b (cost n)) :
    s.inf' hs (realPriority δ b ∘ cost) = realPriority δ b (lexMinimum s hs cost) := by
  obtain ⟨m, hm, hMin⟩ := Finset.exists_mem_eq_inf' hs (toLex ∘ cost)
  have he : lexMinimum s hs cost = cost m := congrArg ofLex hMin
  rw [he]
  apply le_antisymm (Finset.inf'_le _ hm)
  apply Finset.le_inf'
  intro n hn
  have hle : toLex (cost m) ≤ toLex (cost n) := by
    change (toLex ∘ cost) m ≤ (toLex ∘ cost) n
    rw [← hMin]
    exact Finset.inf'_le _ hn
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (hcmp m hm n hn hlt).le
  · exact le_of_eq (congrArg (realPriority δ b) (toLex_inj.mp heq))

private theorem gaussCosts_priority (δ : ℝ) (w : σ → Fin b → ℚ) :
    (realPriority δ b).toAddMonoidHom.comp (gaussCosts w) =
      gaussCosts (realPriority δ b ∘ w) := by
  classical
  apply Finsupp.addHom_ext
  intro i n
  change realPriority δ b (gaussCosts w (Finsupp.single i n)) = _
  simp only [gaussCosts_single, Function.comp_apply, map_nsmul]

variable (p : ℕ)

/-- The scalar test over the prime field with lexicographic weights. -/
def primeLexGraphTest (w : σ → Fin b → ℚ) (N : ι → MvPolynomial σ ℤ)
    (D : MvPolynomial σ ℤ) (values : ι → Fin b → ℚ) : Prop :=
  ∃ hd : primeReduce p D ≠ 0, ∃ hn : ∀ i, primeReduce p (N i) ≠ 0,
    ∀ i, lexMinimum (primeReduce p (N i)).support (MvPolynomial.support_nonempty.mpr (hn i))
        (gaussCosts w) -
      lexMinimum (primeReduce p D).support (MvPolynomial.support_nonempty.mpr hd)
        (gaussCosts w) = values i

end Counting
