import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination

/-! # The canonical one-form in cotangent coordinates -/

namespace Counting

open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ι : Type*} [Fintype ι]

local notation "Cot" => (ι → L) × (ι → L)

private def formPair : LinearMap.BilinForm L Cot :=
  LinearMap.mk₂ L (fun x y => x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1)
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, add_dotProduct, dotProduct_add]; abel)
    (by
      intro r x y
      change (r • x.2) ⬝ᵥ y.1 - y.2 ⬝ᵥ (r • x.1) = r • (x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1)
      rw [smul_dotProduct, dotProduct_smul, smul_sub])
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, add_dotProduct, dotProduct_add]; abel)
    (by
      intro r x y
      change x.2 ⬝ᵥ (r • y.1) - (r • y.2) ⬝ᵥ x.1 = r • (x.2 ⬝ᵥ y.1 - y.2 ⬝ᵥ x.1)
      rw [smul_dotProduct, dotProduct_smul, smul_sub])

private theorem formPair_apply (v w : Cot) :
    formPair v w = v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1 := rfl

private theorem formPair_refl : (formPair : LinearMap.BilinForm L Cot).IsRefl := by
  intro v w h
  rw [formPair_apply] at h ⊢
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

private theorem formPair_left (v : Cot) (h : ∀ w, formPair v w = 0) : v = 0 := by
  classical
  have h₁ : v.1 = 0 := funext fun i => by
    change v.1 i = 0
    have hi := h (0, Pi.single i 1)
    simpa only [formPair_apply, dotProduct_zero, single_one_dotProduct, zero_sub, neg_eq_zero]
      using hi
  have h₂ : v.2 = 0 := funext fun i => by
    change v.2 i = 0
    have hi := h (Pi.single i 1, 0)
    simpa only [formPair_apply, zero_dotProduct, dotProduct_single_one, sub_zero] using hi
  exact Prod.ext h₁ h₂

private theorem formPair_nondegenerate :
    (formPair : LinearMap.BilinForm L Cot).Nondegenerate :=
  ⟨formPair_left, fun v h => formPair_left v fun w => formPair_refl w v (h w)⟩

/-- A zero pullback of the canonical one-form makes its exterior differential vanish.

The displayed expression is the cotangent-coordinate differential, computed by the
derivation commutator, which is again a derivation in arbitrary characteristic. -/
theorem cotangent_differential_zero (x ξ : ι → L)
    (h : ∀ D : Derivation K L L, ∑ i, ξ i * D (x i) = 0)
    (D E : Derivation K L L) :
    (fun i => D (ξ i)) ⬝ᵥ (fun i => E (x i)) -
      (fun i => E (ξ i)) ⬝ᵥ (fun i => D (x i)) = 0 := by
  classical
  have hD := congrArg D (h E)
  have hE := congrArg E (h D)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, Finset.sum_add_distrib]
    at hD hE
  have hDE : (∑ i, ξ i * D (E (x i))) - (∑ i, ξ i * E (D (x i))) = 0 := by
    simpa only [Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib] using h ⁅D, E⁆
  have hcomm (D E : Derivation K L L) :
      (∑ i, E (x i) * D (ξ i)) = ∑ i, D (ξ i) * E (x i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm D E] at hD
  rw [hcomm E D] at hE
  simp only [dotProduct]
  linear_combination hD - hE - hDE

private def derivationConstants (D : Derivation K L L) : IntermediateField K L where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x + y) = 0
    simp [hx, hy]
  mul_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x * y) = 0
    simp [hx, hy]
  inv_mem' := by
    intro x hx
    change D x = 0 at hx
    change D x⁻¹ = 0
    simp [Derivation.leibniz_inv, hx]
  algebraMap_mem' := D.map_algebraMap

omit [Fintype ι] in
private theorem injective_cotangent_eval (x ξ : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range x ∪ Set.range ξ) = ⊤) :
    Function.Injective (fun D : Derivation K L L => (D ∘ x, D ∘ ξ)) := by
  intro D E he
  have hx := congrArg Prod.fst he
  have hξ := congrArg Prod.snd he
  have hle : IntermediateField.adjoin K (Set.range x ∪ Set.range ξ) ≤
      derivationConstants (D - E) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change (D - E) (x i) = 0
      rw [Derivation.sub_apply]
      exact sub_eq_zero.mpr (congrFun hx i)
    · change (D - E) (ξ i) = 0
      rw [Derivation.sub_apply]
      exact sub_eq_zero.mpr (congrFun hξ i)
  rw [hgen] at hle
  ext z
  have hz : (D - E) z = 0 := hle (show z ∈ (⊤ : IntermediateField K L) from trivial)
  rw [Derivation.sub_apply] at hz
  exact sub_eq_zero.mp hz

/-- An injective cotangent-coordinate differential identifies the tangent space with
an isotropic subspace of the ambient cotangent space. -/
theorem cotangent_finrank_le_of_injective (x ξ : ι → L)
    (hinj : Function.Injective (fun D : Derivation K L L => (D ∘ x, D ∘ ξ)))
    (h : ∀ D : Derivation K L L, ∑ i, ξ i * D (x i) = 0) :
    Module.finrank L (Derivation K L L) ≤ Fintype.card ι := by
  classical
  let e : Derivation K L L →ₗ[L] Cot :=
    { toFun := fun D => (D ∘ x, D ∘ ξ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := hinj
  let W := LinearMap.range e
  let B : LinearMap.BilinForm L Cot := formPair
  have hW : W ≤ B.orthogonal W := by
    rintro _ ⟨D, rfl⟩ _ ⟨E, rfl⟩
    exact cotangent_differential_zero x ξ h E D
  have hdim := B.finrank_add_finrank_orthogonal formPair_refl W
  rw [B.orthogonal_top_eq_bot formPair_nondegenerate, inf_bot_eq, finrank_bot, add_zero]
    at hdim
  have hj := Submodule.finrank_mono hW
  have heqdim : Module.finrank L W = Module.finrank L (Derivation K L L) :=
    LinearMap.finrank_range_of_inj he
  simp only [Module.finrank_prod, Module.finrank_pi] at hdim
  omega

/-- The field-valued tangent space of an isotropic cotangent-coordinate locus has at most
half the ambient dimension. The coordinates are taken in its function field. -/
theorem cotangent_finrank_le (x ξ : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range x ∪ Set.range ξ) = ⊤)
    (h : ∀ D : Derivation K L L, ∑ i, ξ i * D (x i) = 0) :
    Module.finrank L (Derivation K L L) ≤ Fintype.card ι :=
  cotangent_finrank_le_of_injective x ξ (injective_cotangent_eval x ξ hgen) h

end Counting
