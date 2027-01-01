module

public import SchubertCounting.FPFields.TowerFrobenius

/-!
# The tower data needed by the rounding callback

Expose the certified scalar embedding and relative basis with the requested positive
degree, together with both coordinate transfers.
-/

@[expose] public section

namespace FPFields

open Complexity FPLinearAlgebra LinearProgramming

variable (P D H : List Bool → ℕ) (T : List Bool → List Bool)
  (hP : UnaryFn P) (hDp : ∀ z, 0 < D z) (hD : UnaryFn D) (hH : UnaryFn H)
  [∀ z, Fact (P z).Prime] (hT : T ∈ FP)

local notation "B₀" => robCode P D T hDp hP hD hT
local notation "F₁" => towerField P D H T hP hDp hD hH hT

/-- The field, Frobenius, relative basis and coordinate transfers for a rounding call. -/
theorem towerCodedModel (z : List Bool) (hv : ValidTab (P z) (D z) (T z))
    {h : ℕ} (hh : max 1 (H z) = h + 1) :
    ∃ alg : Algebra ((B₀).K z) ((F₁).K z),
      letI := alg
      ∃ (σ : (F₁).K z ≃ₐ[(B₀).K z] (F₁).K z) (b : Module.Basis (Fin (h + 1)) ((B₀).K z) ((F₁).K z)),
        orderOf σ = h + 1 ∧
        (∀ j : Fin (h + 1), towerBasisS P D H z j.val = (F₁).enc z (b j)) ∧
        (∀ a, towerFrobS P D H T hP hDp hD hH z ((F₁).enc z a) = (F₁).enc z (σ a)) ∧
        (∀ a, liftCoords (P z) (D z) (max 1 (H z) * D z) ((B₀).enc z a) =
          (F₁).enc z (algebraMap ((B₀).K z) ((F₁).K z) a)) ∧
        ∀ a, ((F₁).enc z (algebraMap ((B₀).K z) ((F₁).K z) a)).take (D z * P z) =
          (B₀).enc z a := by
  rw [← hh]
  obtain ⟨_, e, σ, b, hb, hσ, hf, he, -⟩ := towerExtension_with_basis P D H T hP hDp hD hH hT z hv
  refine ⟨e.hom.toRingHom.toAlgebra, σ, b, hσ, hb, hf, he, fun a => ?_⟩
  change ((F₁).enc z (e.hom a)).take (D z * P z) = (B₀).enc z a
  rw [← he a]
  exact take_liftCoords ((B₀).length_enc z a)

end FPFields
