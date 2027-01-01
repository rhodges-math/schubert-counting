module

public import SchubertCounting.SchubertPolynomials.Coinvariants.Divisors
public import SchubertCounting.Permutations.Statistics.ExchangeLength

/-!
# Finite Monk transfer in the rank example

Multiplication by a proper initial variable sum can be moved between the factors of
an integral Schubert structure constant. Transposition covers are enumerated by
their endpoints, with a gap test in place of a second inversion count.
-/

@[expose] public section

namespace Counting.RankExample

open SchubertPolynomial Schubert.FinPermutation FinitaryPerm
open scoped BigOperators

variable {n : ℕ}

/-- Permutations of `Fin n`. -/
abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

/-- The integral coefficient of the finite Schubert product at the given output. -/
noncomputable def coefficient (p q w : Permutation n) : ℤ :=
  structureConst (ofFinite n p) (ofFinite n q) (ofFinite n w)

/-- A rising transposition without an intervening value strictly inside its range. -/
def gapFree (p : Permutation n) (i j : Fin n) : Prop :=
  i < j ∧ p i < p j ∧ ∀ k : Fin n, i < k → k < j → ¬ (p i < p k ∧ p k < p j)

/-- Whether a transposition is gap-free is decidable. -/
instance (p : Permutation n) (i j : Fin n) : Decidable (gapFree p i j) := by
  unfold gapFree
  infer_instance

private theorem positive_lt (i j : Fin n) :
    (positiveIndex n i).val < (positiveIndex n j).val ↔ i < j := by
  change i.val + 1 < j.val + 1 ↔ i.val < j.val
  omega

/-- For increasing endpoints, the gap test is equivalent to raising the length by one. -/
theorem gapFree_iff_length (p : Permutation n) {i j : Fin n} (hij : i < j) :
    gapFree p i j ↔ length (p * Equiv.swap i j) = length p + 1 := by
  have hlen := length_exchange_cover_iff (w := ofFinite n p) ((positive_lt i j).2 hij)
  rw [← ofFinite_swap, ← ofFinite_mul, length_ofFinite, length_ofFinite,
    finiteLength, finiteLength] at hlen
  refine Iff.trans ?_ hlen.symm
  constructor
  · rintro ⟨_, hp, hgap⟩
    refine ⟨(positive_lt i j).2 hij, ?_, ?_⟩
    · rw [ofFinite_apply_position, ofFinite_apply_position, positive_lt]
      exact hp
    · intro a ha hb
      have hbound : (a : ℕ) ≤ n := by
        change (a : ℕ) < j.val + 1 at hb
        omega
      let k := (positiveIndex n).symm ⟨a, hbound⟩
      have he : (positiveIndex n k).val = a :=
        congrArg Subtype.val ((positiveIndex n).apply_symm_apply ⟨a, hbound⟩)
      rw [← he] at ha hb ⊢
      rw [ofFinite_apply_position, ofFinite_apply_position, ofFinite_apply_position,
        positive_lt, positive_lt]
      exact hgap k ((positive_lt i k).1 ha) ((positive_lt k j).1 hb)
  · rintro ⟨_, hp, hgap⟩
    refine ⟨hij, ?_, ?_⟩
    · simpa only [ofFinite_apply_position, positive_lt] using hp
    · intro k ha hb
      have hk := hgap (positiveIndex n k).val ((positive_lt i k).2 ha)
        ((positive_lt k j).2 hb)
      simpa only [ofFinite_apply_position, positive_lt] using hk

/-- The initial-sum Monk operator can be applied to either factor of a product. -/
theorem cut_transfer (cut : Fin (n - 1)) (p q w : Permutation n) :
    (∑ y : Permutation n,
        if Schubert.FinPermutation.MonkCover cut p y then coefficient y q w else 0) =
      ∑ y : Permutation n,
        if Schubert.FinPermutation.MonkCover cut q y then coefficient p y w else 0 := by
  classical
  let B := coinvariantSchubertBasis ℤ n
  let D := coinvariantDivisor ℤ cut
  have h : (D * B p) * B q = B p * (D * B q) := by ring
  let L : Coinvariant ℤ n →ₗ[ℤ] ℤ := (FunLike.evalLinearMap ℤ _ w).comp B.repr.toLinearMap
  have hh := congrArg L h
  dsimp only [B, D] at hh
  simp only [coinvariantDivisor_mul_basis, Finset.sum_mul, Finset.mul_sum,
    ite_mul, zero_mul, mul_zero, map_sum, apply_ite, map_zero] at hh
  simpa only [L, B, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    coinvariantSchubertBasis_repr_mul, coefficient, structureConst] using hh

end Counting.RankExample
