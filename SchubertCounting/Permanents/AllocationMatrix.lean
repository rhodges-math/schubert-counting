module

public import SchubertCounting.Permanents.AllocationSlots
public import SchubertCounting.Permanents.Interval

/-! # The matrix with two labelled places per site

Each allowed site contributes two equal columns to the job matrix. Forgetting their order gives
an allocation, and the two possible orders at every site give the factor two to the number of sites.
-/

@[expose] public section

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq J]

/-- A square job matrix whose columns enumerate the labelled places of the sites. -/
def labelledAllocationMatrix (allowed : J → S → Prop) (capacity : S → ℕ)
    (places : J ≃ (Σ s, Fin (capacity s))) : Matrix J J Bool :=
  fun job column => decide (allowed job (places column).1)

/-- Matching a job matrix is equivalent to matching jobs directly to labelled places. -/
def allocationMatrixMatchingEquiv (allowed : J → S → Prop) (capacity : S → ℕ)
    (places : J ≃ (Σ s, Fin (capacity s))) :
    PerfectMatching (labelledAllocationMatrix allowed capacity places) ≃
      SlotMatching allowed capacity where
  toFun matching := ⟨matching.val.trans places, fun j =>
    of_decide_eq_true (matching.property j)⟩
  invFun matching := ⟨matching.val.trans places.symm, fun j => by
    simpa only [labelledAllocationMatrix, Equiv.trans_apply, Equiv.apply_symm_apply,
      decide_eq_true_eq] using matching.property j⟩
  left_inv matching := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact places.symm_apply_apply (matching.val j)
  right_inv matching := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact places.apply_symm_apply (matching.val j)

/-- The labelled matrix counts allocations times the independent orders within each site. -/
theorem permanent01_labelledAllocationMatrix (allowed : J → S → Prop) (capacity : S → ℕ)
    (places : J ≃ (Σ s, Fin (capacity s))) :
    permanent01 (labelledAllocationMatrix allowed capacity places) =
      Nat.card (CapacityAllocation allowed capacity) * ∏ s, (capacity s).factorial := by
  have h := permanent01_eq_card (labelledAllocationMatrix allowed capacity places)
  rw [← Nat.card_eq_fintype_card] at h
  exact h.trans ((Nat.card_congr
    (allocationMatrixMatchingEquiv allowed capacity places)).trans (card_slotMatching _ _))

/-- The two places at each site in the usual consecutive column order. -/
def twoPlaceEquiv (m : ℕ) : Fin (2 * m) ≃ (Σ _ : Fin m, Fin 2) :=
  (finCongr (Nat.mul_comm 2 m)).trans
    (finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd (Fin m) (Fin 2)).symm)

/-- A list of nonempty allowed intervals for twice as many labelled jobs as sites. -/
structure AllocationIntervals (m : ℕ) where
  /-- The first allowed site of each job. -/
  left : Fin (2 * m) → Fin m
  /-- The last allowed site of each job. -/
  right : Fin (2 * m) → Fin m
  /-- The first endpoint precedes the last. -/
  ordered : ∀ job, left job ≤ right job

namespace AllocationIntervals

variable {m : ℕ}

/-- An interval job may be placed at any site between its endpoints. -/
def allowed (a : AllocationIntervals m) (job : Fin (2 * m)) (site : Fin m) : Prop :=
  a.left job ≤ site ∧ site ≤ a.right job

/-- The allocations fill each site with an unordered pair of jobs. -/
abbrev Allocation (a : AllocationIntervals m) := CapacityAllocation a.allowed (fun _ => 2)

/-- The number of allocations of the labelled interval jobs. -/
def count (a : AllocationIntervals m) : ℕ := Nat.card a.Allocation

/-- Two consecutive columns at every allowed site form the square interval matrix. -/
def matrix (a : AllocationIntervals m) : Matrix (Fin (2 * m)) (Fin (2 * m)) Bool :=
  labelledAllocationMatrix a.allowed (fun _ => 2) (twoPlaceEquiv m)

/-- The site of a column is its quotient by two. -/
theorem column_site (column : Fin (2 * m)) :
    ((twoPlaceEquiv m column).1).val = column.val / 2 := rfl

/-- Matrix entries are the doubled interval endpoints in consecutive column order. -/
theorem matrix_apply (a : AllocationIntervals m) (job column : Fin (2 * m)) :
    a.matrix job column =
      decide ((a.left job).val ≤ column.val / 2 ∧ column.val / 2 ≤ (a.right job).val) := by
  simp only [matrix, labelledAllocationMatrix, allowed, Fin.le_def, column_site]

/-- Doubling the site columns preserves the interval support of each job row. -/
theorem isIntervalMatrix (a : AllocationIntervals m) : IsIntervalMatrix a.matrix := by
  intro job c₁ c₂ c₃ h₁₂ h₂₃ h₁ h₃
  rw [matrix_apply, decide_eq_true_eq] at h₁ h₃ ⊢
  exact ⟨h₁.1.trans (Nat.div_le_div_right h₁₂),
    (Nat.div_le_div_right h₂₃).trans h₃.2⟩

end AllocationIntervals

end Permanents
