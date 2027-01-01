module

public import SchubertCounting.SeriesFields.TowerIntegers
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Values and algebraic independence

Elements of `IterPuiseux n` whose values are linearly independent over `ℚ` are algebraically
independent over `ℂ`, since distinct monomials have distinct values.
-/

@[expose] public section

namespace SeriesFields

namespace IterPuiseux

open MvPolynomial

variable (n : ℕ)

/-- Nonzero constants have value `0`. -/
theorem valVec_algebraMap {z : ℂ} (hz : z ≠ 0) : valVec n (algebraMap ℂ (IterPuiseux n) z) = 0 := by
  have hne : algebraMap ℂ (IterPuiseux n) z ≠ 0 := (map_ne_zero _).2 hz
  have h := val_eq_zero_of_residue_ne_zero n ⟨_, algebraMap_mem_integers n z⟩
    (by rw [residue_algebraMap]; exact hz)
  rw [val_of_ne_zero n hne, ← WithTop.coe_zero, WithTop.coe_inj] at h
  exact congrArg ofLex h

/-- The value of `f^k` is `k` times the value of `f`. -/
theorem valVec_pow {f : IterPuiseux n} (hf : f ≠ 0) : ∀ k : ℕ, valVec n (f ^ k) = k • valVec n f
  | 0 => by rw [pow_zero, valVec_one, zero_smul]
  | k + 1 => by
    rw [pow_succ, valVec_mul n (pow_ne_zero _ hf) hf, valVec_pow hf k, succ_nsmul]

/-- The value of a product of nonzero elements is the sum of the values. -/
theorem valVec_prod {α : Type*} (s : Finset α) (f : α → IterPuiseux n) (hf : ∀ a ∈ s, f a ≠ 0) :
    valVec n (∏ a ∈ s, f a) = ∑ a ∈ s, valVec n (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, valVec_one]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, f b ≠ 0 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valVec_mul n (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

/-- A finite sum of nonzero elements with pairwise distinct values is nonzero. -/
theorem sum_ne_zero_of_injOn {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → IterPuiseux n)
    (hf : ∀ a ∈ s, f a ≠ 0) (hinj : Set.InjOn (fun a => valVec n (f a)) s) :
    ∑ a ∈ s, f a ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hmin⟩ := s.exists_min_image (fun a => toLex (valVec n (f a))) hs
  have hlt : ∀ a ∈ s.erase a₀, val n (f a₀) < val n (f a) := by
    intro a ha
    obtain ⟨hne, has⟩ := Finset.mem_erase.1 ha
    rw [val_of_ne_zero n (hf a₀ ha₀), val_of_ne_zero n (hf a has), WithTop.coe_lt_coe]
    refine lt_of_le_of_ne (hmin a has) fun h => hne ?_
    exact hinj has ha₀ (toLex.injective h).symm
  have htop : val n (f a₀) ≠ ⊤ := by
    rw [val_of_ne_zero n (hf a₀ ha₀)]; exact WithTop.coe_ne_top
  have hsum := AddValuation.map_lt_sum (val n) htop hlt
  rw [← Finset.add_sum_erase s f ha₀]
  intro h0
  have := AddValuation.map_add_eq_of_lt_left (val n) hsum
  rw [h0, AddValuation.map_zero] at this
  exact htop this.symm

/-- **Algebraic independence from values**: nonzero elements of `IterPuiseux n` whose
values are linearly independent over `ℚ` are algebraically independent over `ℂ`, since distinct
monomials in them have distinct values. -/
theorem algebraicIndependent_of_valVec {ι : Type*} (T : ι → IterPuiseux n) (hT : ∀ e, T e ≠ 0)
    (hlin : LinearIndependent ℚ fun e => valVec n (T e)) : AlgebraicIndependent ℂ T := by
  classical
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  set term : (ι →₀ ℕ) → IterPuiseux n :=
    fun d => algebraMap ℂ _ (p.coeff d) * ∏ i ∈ d.support, T i ^ d i
  have hterm : ∀ d ∈ p.support, term d ≠ 0 := fun d hd =>
    mul_ne_zero ((map_ne_zero _).2 (mem_support_iff.1 hd))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hT i))
  have hval : ∀ d ∈ p.support, valVec n (term d) = Finsupp.linearCombination ℚ
      (fun e => valVec n (T e)) (Finsupp.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero d) := by
    intro d hd
    rw [valVec_mul n ((map_ne_zero _).2 (mem_support_iff.1 hd))
        (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hT i)),
      valVec_algebraMap n (mem_support_iff.1 hd), zero_add,
      valVec_prod n _ _ (fun i _ => pow_ne_zero _ (hT i)), Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun i (a : ℚ) => a • valVec n (T i))
        (fun _ => zero_smul _ _), Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [valVec_pow n (hT i), Nat.cast_smul_eq_nsmul]
  have hinj : Set.InjOn (fun d => valVec n (term d)) p.support := by
    intro d hd d' hd' h
    simp only at h
    rw [hval d hd, hval d' hd'] at h
    exact Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective (hlin h)
  apply sum_ne_zero_of_injOn n p.support
    (Finset.ne_empty_iff_nonempty.1 (by rwa [Ne, support_eq_empty])) term hterm hinj
  rw [aeval_def, eval₂_eq] at hp
  exact hp

end IterPuiseux

end SeriesFields
