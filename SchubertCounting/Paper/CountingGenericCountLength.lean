module

public import SchubertCounting.Paper.CountingFormulaDimension
public import SchubertCounting.FlagVarieties.TypeA.Permutations.Basic

/-!
# Coxeter length as the number of inversions

The copied intersection library measures permutations by `Schubert.FinPermutation.length`, the
number of inversions; the paper uses the Coxeter length `ℓ`. They agree
(`coxeterLength_eq_finLength`), so the balance condition `ℓ(w) = ℓ(u) + ℓ(v)` of §1 is the
balance condition of the library.
-/

@[expose] public section

namespace Counting

open BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- The Coxeter length of `a` is the number of inversions of `a⁻¹`. -/
theorem coxeterLength_eq_finLength_symm (a : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).length a = Schubert.FinPermutation.length a.symm := by
  rw [coxeterLength_eq_sum, ← card_pairs, Schubert.FinPermutation.length,
    Schubert.FinPermutation.inversionSet, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun p => ⟨p.1.swap, p.2⟩
      invFun := fun p => ⟨p.1.swap, p.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }

/-- **Coxeter length counts inversions**: `ℓ(a) = #inv(a)`. -/
theorem coxeterLength_eq_finLength (a : Equiv.Perm (Fin n)) :
    (permutationCoxeterSystem n).length a = Schubert.FinPermutation.length a := by
  have h := coxeterLength_eq_finLength_symm a⁻¹
  rwa [CoxeterSystem.length_inv, Equiv.Perm.inv_def, Equiv.symm_symm] at h

end Counting
