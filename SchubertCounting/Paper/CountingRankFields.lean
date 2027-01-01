module

public import SchubertCounting.Paper.CountingRankRoundSpan
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Finite fields for rounding and increasing the normalized rank

Over a finite field `K` there is a cyclic extension of every degree `h`, and a finite extension
of `K` with more than any given number of elements; extending `K` does not change ranks.

* `extendD_extendD`, `extC_extC`: extending constants in two steps;
* `rank_extC_map`: **ranks do not change** when a substitution over `K` is read over `K' ⊇ K`;
* `exists_cyclic`: a cyclic extension `L/K` of degree `h` with a generator `σ` of order `h`;
* `exists_large_ext`: a finite extension of `K` with more than `N` elements.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k : Type*} [Field k] {r : ℕ}

section Tower

variable {K K' : Type*} [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

/-- **Extending constants in two steps.** -/
theorem extendD_extendD (d : SkewD k r) :
    extendD (k := K) K' r (extendD K r d) = extendD K' r d :=
  Subtype.ext (MNSeries.coeff_injective (funext fun g => by
    change algebraMap K K' (algebraMap k K (d.1.coeff g)) = algebraMap k K' (d.1.coeff g)
    rw [← IsScalarTower.algebraMap_apply]))

variable {F : Type*} [Fintype F] {n : ℕ}

omit [Fintype F] in
/-- `extC` in two steps. -/
theorem extC_extC (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) :
    extC K' (extC K C) = extC K' C := by
  funext i
  ext p q
  simp only [extC, Matrix.map_apply, extendD_extendD]

/-- **Ranks do not change under an extension of the field of scalars.** -/
theorem rank_extC_map {ι : Type*} [Fintype ι]
    (C : F → Matrix (Fin n) (Fin n) (SkewD k r)) (Y : F → Matrix ι ι K) :
    rightRank (tensMat (extC K' C) fun i => (Y i).map (algebraMap K K')) =
      rightRank (tensMat (extC K C) Y) := by
  rw [← extC_extC (K := K), tensMat_extC, rightRank_map_ringHom]

end Tower

/-- **A cyclic extension of degree `h`** of a finite field. -/
theorem exists_cyclic (K : Type*) [Field K] [Finite K] (h : ℕ) [NeZero h] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (σ : L ≃ₐ[K] L),
      finrank K L = h ∧ orderOf σ = h := by
  have hp : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  refine ⟨FiniteField.Extension K (ringChar K) h, inferInstance, inferInstance,
    FiniteField.Extension.frob K (ringChar K) h, FiniteField.finrank_extension K _ h, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers fun g => ?_,
    FiniteField.natCard_algEquiv_extension]
  obtain ⟨i, -, hi⟩ := FiniteField.Extension.exists_frob_pow_eq K (ringChar K) h g
  exact ⟨i, by simp only [zpow_natCast, hi]⟩

/-- **A finite extension with more than `N` elements.** -/
theorem exists_large_ext (K : Type*) [Field K] [Finite K] [Algebra k K] (N : ℕ) :
    ∃ (K' : Type) (_ : Field K') (_ : Fintype K') (_ : Algebra K K') (_ : Algebra k K')
      (_ : IsScalarTower k K K'), Module.Finite K K' ∧ N < Fintype.card K' := by
  have hp : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  let K' := FiniteField.Extension K (ringChar K) (N + 1)
  let _ : Algebra k K' := ((algebraMap K K').comp (algebraMap k K)).toAlgebra
  have ht : IsScalarTower k K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨K', inferInstance, Fintype.ofFinite _, inferInstance, inferInstance, ht,
    inferInstance, ?_⟩
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension]
  have h2 : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K)
    omega
  calc N < 2 ^ N := Nat.lt_two_pow_self
    _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ Nat.card K ^ (N + 1) := Nat.pow_le_pow_left h2 _

end Counting
