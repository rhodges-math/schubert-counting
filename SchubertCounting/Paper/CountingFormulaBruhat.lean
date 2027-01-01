module

public import SchubertCounting.Paper.CountingFormulaDimension
import all TauCeti.GroupTheory.Coxeter.Bruhat.Basic

/-!
# Left multiplication by `w₀` reverses the Bruhat order (Theorem 1.5)

Theorem 1.5 assumes `u ≤ w` and `v ≤ w`; with `a = w₀u`, `a' = w₀v`, `z = w₀w` (§2.4) these are
the comparisons `z ≤ a` and `z ≤ a'` used by the charts.
* `bruhatLE_rev_mul_iff`: `w₀ w ≤ w₀ u ↔ u ≤ w`, since `ℓ(w₀ x) = ℓ(w₀) - ℓ(x)` and `w₀` conjugates
  reflections to reflections.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA

variable {n : ℕ}

/-- A Bruhat step `u → t u` becomes the step `w₀ t u → w₀ u` after left multiplication by `w₀`. -/
theorem bruhatStep_rev_mul {u w : Equiv.Perm (Fin n)}
    (h : (permutationCoxeterSystem n).BruhatStep u w) :
    (permutationCoxeterSystem n).BruhatStep (Fin.revPerm * w) (Fin.revPerm * u) := by
  obtain ⟨t, ht, rfl, hlt⟩ := h
  refine ⟨Fin.revPerm * t * Fin.revPerm⁻¹, ht.conj _, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc t, ht.mul_self, one_mul]
  · have h1 := length_rev_mul_add u
    have h2 := length_rev_mul_add (t * u)
    omega

/-- Left multiplication by `w₀` reverses Bruhat comparisons. -/
theorem BruhatLE.rev_mul {u w : Equiv.Perm (Fin n)}
    (h : (permutationCoxeterSystem n).BruhatLE u w) :
    (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u) := by
  induction h with
  | refl => exact CoxeterSystem.bruhatLE_refl _ _
  | tail _ hs ih => exact (bruhatStep_rev_mul hs).bruhatLE.trans ih

/-- **`w₀ w ≤ w₀ u` iff `u ≤ w`**: the hypotheses `u ≤ w`, `v ≤ w` of Theorem 1.5 are the
comparisons `z ≤ a`, `z ≤ a'`. -/
theorem bruhatLE_rev_mul_iff {u w : Equiv.Perm (Fin n)} :
    (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u) ↔
      (permutationCoxeterSystem n).BruhatLE u w := by
  refine ⟨fun h => ?_, BruhatLE.rev_mul⟩
  have h' := BruhatLE.rev_mul h
  have hr : ∀ x : Equiv.Perm (Fin n), Fin.revPerm * (Fin.revPerm * x) = x := fun x => by
    rw [← mul_assoc]
    ext i
    simp [Equiv.Perm.mul_apply]
  rwa [hr, hr] at h'

end Counting
