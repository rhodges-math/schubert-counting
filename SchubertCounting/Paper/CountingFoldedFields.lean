module

public import SchubertCounting.Paper.CountingFoldedOrder
public import SchubertCounting.Paper.CountingFoldedLastStep
public import SchubertCounting.Paper.CountingFoldedSizes
public import SchubertCounting.Paper.CountingFoldedSquareData

/-! # Central fields and generators for the fixed tuple -/

@[expose] public section

namespace Counting

open Module

/-- The extension of degree `n` of the finite field `K` (of degree `n` when `n ≠ 0`). -/
noncomputable abbrev foldedFieldExtension (K : Type*) [Field K] [Finite K]
    (n : ℕ) : Type :=
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  FiniteField.Extension K (ringChar K) n

/-- The prescribed degree of the central extension. -/
theorem foldedFieldExtension_degree (K : Type*) [Field K] [Finite K] (n : ℕ) [NeZero n] :
    finrank K (foldedFieldExtension K n) = n := by
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  exact FiniteField.finrank_extension K (ringChar K) n

/-- The cardinality follows from the prescribed degree. -/
theorem foldedFieldExtension_card (K : Type*) [Field K] [Finite K] (n : ℕ) [NeZero n] :
    Nat.card (foldedFieldExtension K n) = (Nat.card K) ^ n := by
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  exact FiniteField.natCard_extension K (ringChar K) n

/-- Over a working field with sufficient distinct nonzero trials, the two quadratic
extensions and their last-step generators give all the fixed square data. -/
theorem exists_foldedSquareData_overK (K : Type) [Field K] [Fintype K] (s l : ℕ)
    (hs : 0 < s) (hl : 0 < l) (hK : (foldedStretchLimit s l) ^ 2 + 2 ≤ Fintype.card K) :
    ∃ (L M : Type) (_ : Field L) (_ : Field M) (_ : Fintype L) (_ : Fintype M)
      (_ : Algebra K L) (_ : Algebra K M) (_ : Algebra L M) (_ : IsScalarTower K L M)
      (T : FoldedSquareData (K := K) (L := L) (M := M) s l),
      T.m + 1 = foldedCycle s l ∧ T.q = foldedOrbitCount s l ∧ finrank K M = T.q := by
  classical
  let u := foldedCycleExponent s l - 1
  let v := foldedOrbitExponent s l - (u + 1) - 1
  have hu : u + 1 = foldedCycleExponent s l := by
    have he := foldedCycleExponent_pos hs hl
    dsimp only [u]
    omega
  have hv : u + 1 + v + 1 = foldedOrbitExponent s l := by
    have he := foldedOrbitExponent_lt (l := l) hs
    dsimp only [v]
    omega
  let _ : NeZero (2 ^ u) := ⟨by positivity⟩
  let _ : NeZero (2 ^ v) := ⟨by positivity⟩
  let P := foldedFieldExtension K (2 ^ u)
  let _ : Fintype P := Fintype.ofFinite P
  let L := foldedFieldExtension P 2
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Algebra K L := ((algebraMap P L).comp (algebraMap K P)).toAlgebra
  let _ : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Q := foldedFieldExtension L (2 ^ v)
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Algebra K Q := ((algebraMap L Q).comp (algebraMap K L)).toAlgebra
  let _ : IsScalarTower K L Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M := foldedFieldExtension Q 2
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Algebra L M := ((algebraMap Q M).comp (algebraMap L Q)).toAlgebra
  let _ : Algebra K M := ((algebraMap Q M).comp (algebraMap K Q)).toAlgebra
  let _ : IsScalarTower K Q M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hP : finrank K P = 2 ^ u := foldedFieldExtension_degree K (2 ^ u)
  have hL : finrank P L = 2 := foldedFieldExtension_degree P 2
  have hDimL : finrank K L = 2 ^ (u + 1) := by
    rw [← Module.finrank_mul_finrank K P L, hP, hL, pow_succ]
  have hQ₀ : finrank L Q = 2 ^ v := foldedFieldExtension_degree L (2 ^ v)
  have hQ : finrank K Q = 2 ^ (u + 1 + v) := by
    rw [← Module.finrank_mul_finrank K L Q, hDimL, hQ₀, ← pow_add]
  have hM : finrank Q M = 2 := foldedFieldExtension_degree Q 2
  have hDimM : finrank K M = 2 ^ (u + 1 + v + 1) := by
    rw [← Module.finrank_mul_finrank K Q M, hQ, hM, pow_succ]
  obtain ⟨α, hα⟩ := exists_foldedQuadratic_generator hL
  obtain ⟨β, hβ⟩ := exists_foldedQuadratic_generator hM
  have hβ0 : β ≠ 0 := by
    intro hZero
    exact hβ ⟨0, by simp [hZero]⟩
  let W : Finset K := Finset.univ.erase 0
  have hW : foldedStretchLimit s l * foldedStretchLimit s l < W.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [pow_two] at hK
    omega
  obtain ⟨γ, _, hγ⟩ :=
      exists_foldedOrder_of_large_trials (foldedStretchLimit s l) W hW (by simp [W])
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic K M
  let m := foldedCycle s l - 1
  have hm : m + 1 = foldedCycle s l := by
    have hPos : 0 < foldedCycle s l := by unfold foldedCycle; positivity
    dsimp only [m]
    omega
  have hCycle : m + 1 = 2 ^ (u + 1) := by rw [hm, hu]; rfl
  have hOrbit : foldedOrbitCount s l = 2 ^ (u + 1 + v + 1) := by rw [hv]; rfl
  let T : FoldedSquareData (K := K) (L := L) (M := M) s l := {
    b := foldedInputCount s l
    m := m
    q := foldedOrbitCount s l
    γ := γ
    α := α
    β := β
    σ := σ
    τ := τ
    gap := hm.trans (foldedCycle_gap hs)
    large := hm.symm ▸ foldedCycle_large s l
    order_bound := by
      rw [hm]
      exact hγ.le
    distinct_α := by
      rw [hCycle]
      exact foldedQuadratic_orbit u hP hL α hα
    σ_pow := by
      rw [hCycle, ← hDimL, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L]
      exact pow_orderOf_eq_one σ
    τ_extends := by
      intro x
      change (algebraMap L M x) ^ Fintype.card K = algebraMap L M (x ^ Fintype.card K)
      rw [map_pow]
    β_ne := hβ0
    distinct_β := by
      rw [hOrbit]
      exact foldedQuadratic_orbit (u + 1 + v) hQ hM β hβ
    orbit_bound := hm.symm ▸ foldedOrbit_large s l }
  exact ⟨L, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, T, hm, rfl, hDimM.trans hOrbit.symm⟩

end Counting
