module

public import SchubertCounting.RelativizedClasses.Padding
public import SchubertCounting.RelativizedClasses.Randomized
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Polynomial padding of randomized counting verifiers -/

@[expose] public section

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Pair an input with its unary accuracy request. -/
def accuracyPair (x : List Bool) (s : ℕ) : List Bool :=
  pair x (List.replicate s true)

/-- Pairing an input with a computable unary accuracy is polynomial-time. -/
theorem accuracyPair_mem_FP {S : List Bool → ℕ} (hS : UnaryFn S) :
    (fun x => accuracyPair x (S x)) ∈ FP :=
  mem_FP_pair id_mem_FP (hS.replicate_mem_FP true)

/-- A counting verifier's value at the requested input and seed. -/
def countOnSeed (verifier : Language) (witnessLength : List Bool → ℕ)
    (input seed : List Bool) : ℕ :=
  witnessCount verifier (witnessLength input) (pair input seed)

/-- The fraction of seeds on which a test holds. -/
def seedFraction (m : ℕ) (good : List Bool → Prop) : ℝ :=
  (((Finset.univ : Finset (Fin m → Bool)).filter
    (fun R => good (List.ofFn R))).card : ℝ) / 2 ^ m

/-- Dropping extra seed bits preserves the successful fraction. -/
theorem seedFraction_take {m k : ℕ} (hmk : m ≤ k) (good : List Bool → Prop) :
    seedFraction k (fun seed => good (seed.take m)) = seedFraction m good := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmk
  let short := (Finset.univ : Finset (Fin m → Bool)).filter (fun R => good (List.ofFn R))
  let surplus := (Finset.univ : Finset (Fin e → Bool))
  let long := (Finset.univ : Finset (Fin (m + e) → Bool)).filter
    (fun R => good ((List.ofFn R).take m))
  have hcard : (short ×ˢ surplus).card = long.card := by
    refine Finset.card_bij (fun R _ => Fin.append R.1 R.2) ?_ ?_ ?_
    · intro R hR
      have hgood := (Finset.mem_filter.mp (Finset.mem_product.mp hR).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [List.ofFn_fin_append] using hgood⟩
    · intro R _ T _ h
      exact (Fin.appendEquiv m e).injective h
    · intro R hR
      let split := (Fin.appendEquiv (α := Bool) m e).symm R
      have hs : Fin.append split.1 split.2 = R := (Fin.appendEquiv m e).apply_symm_apply R
      have hgood := (Finset.mem_filter.mp hR).2
      have hh : split.1 ∈ short := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hs, List.ofFn_fin_append] at hgood
        simpa using hgood
      exact ⟨split, Finset.mem_product.mpr ⟨hh, Finset.mem_univ _⟩, hs⟩
  unfold seedFraction
  change (long.card : ℝ) / 2 ^ (m + e) = (short.card : ℝ) / 2 ^ m
  rw [← hcard, Finset.card_product, Nat.cast_mul, pow_add]
  have he : surplus.card = 2 ^ e := by
    simp [surplus]
  rw [he, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- A verifier reads the seed prefix after a polynomial-time input preprocessing step. -/
def prefixSeedVerifier (prepare : List Bool → List Bool) (seedLength : List Bool → ℕ)
    (verifier : Language) : Language :=
  {code |
    let x := prepare (pairFst (pairFst code))
    pair (pair x ((pairSnd (pairFst code)).take (seedLength x))) (pairSnd code) ∈ verifier}

/-- Truncating the seed and preparing the input preserve polynomial verification. -/
theorem prefixSeedVerifier_mem_P {prepare : List Bool → List Bool} (hp : prepare ∈ FP)
    {seedLength : List Bool → ℕ} (hR : UnaryFn seedLength)
    {verifier : Language} (hV : verifier ∈ P) :
    prefixSeedVerifier prepare seedLength verifier ∈ P := by
  have hx := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hp
  have hseed := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hprefix := take_mem_FP hseed (hR.comp hx)
  exact mem_P_of_fpPred ((fpPred_of_mem_P hV).comp
    (mem_FP_pair (mem_FP_pair hx hprefix) pairSnd_mem_FP))

/-- The prefix verifier has exactly the original count at the shortened seed. -/
theorem witnessCount_prefixSeed (prepare : List Bool → List Bool)
    (seedLength : List Bool → ℕ) (verifier : Language)
    (k : ℕ) (x seed : List Bool) :
    witnessCount (prefixSeedVerifier prepare seedLength verifier) k (pair x seed) =
      witnessCount verifier k (pair (prepare x) (seed.take (seedLength (prepare x)))) := by
  simp only [witnessCount, prefixSeedVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair]

end RelativizedClasses
