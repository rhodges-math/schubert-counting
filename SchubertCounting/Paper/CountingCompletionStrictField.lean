module

public import SchubertCounting.Paper.CountingCompletionStrictSubst
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Large fields for the proof that the least pair is homogeneous

* `secondPencil_tower`: a substitution over `K₀` read over `K₁ ⊇ K₀` gives the pencil with the
  constants extended, so it keeps its determinant order (`exists_large_minimizer`): a minimizing
  substitution exists over finite extensions of `𝕜` of every size;
* `eq_zero_of_zpow_eq_one`: if `λ^n = 1` for all `λ ∈ K^×` and `|n| + 1 < |K|`, then `n = 0`;
* `exists_coeffL_lower`: the exponents of a series are bounded below.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Tower

variable {k : Type} [Field k] {r : ℕ} {K₀ K₁ : Type} [Field K₀] [Field K₁] [Algebra k K₀]
  [Algebra K₀ K₁] [Algebra k K₁] [IsScalarTower k K₀ K₁]

/-- Extending constants in two steps. -/
theorem extendD_tower (x : SkewD k r) :
    extendD (k := K₀) K₁ r (extendD K₀ r x) = extendD K₁ r x :=
  Subtype.ext (MNSeries.coeff_injective (funext fun g => by
    change algebraMap K₀ K₁ (algebraMap k K₀ (x.1.coeff g)) = algebraMap k K₁ (x.1.coeff g)
    rw [← IsScalarTower.algebraMap_apply]))

/-- Extending the constants of series in two steps. -/
theorem extendL_tower (x : Laur (SkewD k r)) :
    extendL (k := K₀) K₁ r (extendL K₀ r x) = extendL K₁ r x :=
  laur_ext fun t => by
    rw [extendL_eq_mapL, extendL_eq_mapL, extendL_eq_mapL, coeffL_mapL, coeffL_mapL,
      coeffL_mapL, extendD_tower]

variable {s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

/-- A substitution over `K₀` read over `K₁`. -/
theorem secondPencil_tower {h : ℕ} (Y : F → Matrix (Fin h) (Fin h) K₀) :
    P.secondPencil K₁ (fun f => (Y f).map (algebraMap K₀ K₁)) =
      (P.secondPencil K₀ Y).map (extendL (k := K₀) K₁ r) := by
  refine Matrix.ext fun p q => ?_
  simp only [OptData.secondPencil, Matrix.map_apply, map_sum, map_mul, rawMat_extend (K := K₁),
    rawMat_extend (K := K₀), extendL_tower, extendL_constL]

end Tower

section Large

variable {k : Type} [Field k]

/-- A finite extension of a finite field with more than `N` elements. -/
theorem exists_big_ext (K : Type) [Field K] [Finite K] [Algebra k K] (N : ℕ) :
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

variable [Fintype k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

/-- **Minimizing substitutions over large fields**: a substitution over a finite extension `K₀`
with determinant order `e` gives one over a finite extension with more than `N` elements. -/
theorem exists_large_minimizer {h : ℕ} {e : ℤ} (K₀ : Type) [Field K₀] [Algebra k K₀]
    [FiniteDimensional k K₀] (Y : F → Matrix (Fin h) (Fin h) K₀)
    (hY : IsOrdDet (P.secondPencil K₀ Y) e) (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Y' : F → Matrix (Fin h) (Fin h) K), N < Fintype.card K ∧
        IsOrdDet (P.secondPencil K Y') e := by
  have : Finite K₀ := Module.finite_of_finite k
  obtain ⟨K, _, _, _, _, _, hfin, hN⟩ := exists_big_ext (k := k) K₀ N
  refine ⟨K, inferInstance, inferInstance, inferInstance, Module.Finite.trans K₀ K,
    fun f => (Y f).map (algebraMap K₀ K), hN, ?_⟩
  rw [secondPencil_tower, extendL_eq_mapL]
  exact hY.mapL

end Large

/-- If `λ^n = 1` for every `λ ∈ K^×` and `|n| + 1 < |K|`, then `n = 0`. -/
theorem eq_zero_of_zpow_eq_one {K : Type} [Field K] [Fintype K] {n : ℤ}
    (hn : n.natAbs + 1 < Fintype.card K) (h : ∀ lam : Kˣ, lam ^ n = 1) : n = 0 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  have hdvd : (orderOf g : ℤ) ∣ n := orderOf_dvd_iff_zpow_eq_one.mpr (h g)
  rw [hord, Nat.card_eq_fintype_card, Fintype.card_units] at hdvd
  refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
  have h1 : 1 ≤ Fintype.card K := by omega
  have h3 : (n.natAbs : ℤ) + 1 < Fintype.card K := by exact_mod_cast hn
  rw [Int.natCast_natAbs] at h3
  rw [Nat.cast_sub h1, Nat.cast_one]
  linarith

/-- The exponents of a series are bounded below. -/
theorem exists_coeffL_lower {D : Type*} [DivisionRing D] (x : Laur D) :
    ∃ lo : ℤ, ∀ t, coeffL x t ≠ 0 → lo ≤ t := by
  by_cases hne : (Function.support x.coeff).Nonempty
  · refine ⟨Multiplicative.toAdd (x.isPWO_support.isWF.min hne), fun t ht => ?_⟩
    exact Multiplicative.toAdd_le.mpr (x.isPWO_support.isWF.min_le hne ht)
  · exact ⟨0, fun t ht => absurd ⟨_, ht⟩ hne⟩

end Counting
