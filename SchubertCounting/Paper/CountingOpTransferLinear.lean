module

public import SchubertCounting.Paper.CountingGenRealAlg
public import SchubertCounting.Paper.CountingGaussTransferChart

/-! # Prescribed entries of `A S B` over the division algebra `𝒟_T`

For matrices `A, B` over `𝒟_T` and positions `r_f`, `f ∈ I`, the map
`S ↦ ((A S B)_{r_f})_f` on the matrices `S` supported on `I` is linear over the center
`F(T)` of `𝒟_T`. If only `S = 0` is sent to `0`, it is surjective, since `𝒟_T` is finite
dimensional over `F(T)`.

* `entryMap`: the map `S ↦ ((A S B)_{r_f})_f`, linear over `F(T)`.
* `exists_supported_solution`: an injective `entryMap` takes every value.
-/

@[expose] public section

namespace Counting.OpTransfer

open Matrix Incidence GenReal CyclicText

noncomputable section

variable {n : ℕ} (z : Equiv.Perm (Fin n)) (k : Type) [Field k] (m : ℕ) (T : Type)

/-- The map `S ↦ ((A S B)_{r_f})_{f ∈ I}` on the matrices `S` over `𝒟_T` supported on `I`,
linear over the center `F(T)`. -/
def entryMap (A B : Matrix (Fin n) (Fin n) (realAlg k m T)) (r : AllowedPos z → Fin n × Fin n) :
    (AllowedPos z → realAlg k m T) →ₗ[CycFixed k m T] (AllowedPos z → realAlg k m T) where
  toFun S f := (A * supportedMatrix S * B) (r f).1 (r f).2
  map_add' S S' := by
    funext f
    simp only [mul_supportedMatrix_mul_apply, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' c S := by
    funext f
    simp only [mul_supportedMatrix_mul_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [realAlg_smul, realAlg_smul, ← mul_assoc _ (realCentral k m T c), ← realCentral_commute,
      mul_assoc, mul_assoc, mul_assoc]

/-- If `(A S B)_{r_f} = 0` for all `f` only when `S = 0`, then the entries `(A S B)_{r_f}` take
any prescribed values `t_f` for some `S` supported on `I`. -/
theorem exists_supported_solution (A B : Matrix (Fin n) (Fin n) (realAlg k m T))
    (r : AllowedPos z → Fin n × Fin n)
    (hinj : ∀ S : AllowedPos z → realAlg k m T,
      (∀ f, (A * supportedMatrix S * B) (r f).1 (r f).2 = 0) → S = 0)
    (t : AllowedPos z → realAlg k m T) :
    ∃ S : AllowedPos z → realAlg k m T, ∀ f, (A * supportedMatrix S * B) (r f).1 (r f).2 = t f := by
  have hi : Function.Injective (entryMap z k m T A B r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun S hS => hinj S fun f => congrFun hS f
  obtain ⟨S, hS⟩ := LinearMap.injective_iff_surjective.mp hi t
  exact ⟨S, fun f => congrFun hS f⟩

end

end Counting.OpTransfer
