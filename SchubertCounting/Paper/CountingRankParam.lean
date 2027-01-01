module

public import SchubertCounting.Paper.CountingRankParamLift

/-!
# The common domain with parameters in the constants

The existence and identity assertions of the common domain hold also with independent commuting
parameters `Y` in the field of constants. The fields of constants are those of the field
convention of the lattice optimizer (`Counting.ParamField`): a finite field `𝕜`, or the
field `𝕜(Y)` of rational functions in finitely many commuting parameters over a finite field.

* `CommonPencilParam` is the common invertible evaluation over these fields: invertible
  affine pencils of total order `N` have a common invertible evaluation at some size `ℓ ≤ N + 2`
  over a finite extension of the field of constants.
* `commonPencilParam_of_commonPencil`: it follows from the common domain over finite fields:
  specialize the parameters at a point `y₀` over a finite extension `K'` of `𝕜` avoiding
  the poles of the coefficients and the zeros of the finitely many leading coefficients used in
  the series inversion (`Counting.exists_spec_point`), evaluate the specialized pencils over
  `K'` by the common domain, and observe that the determinant at the same matrices before
  specialization is nonzero (`Counting.exists_lift_pencil`).
* The identity assertion (`RationalIdentity`) is proved for every field of constants.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- The fields of constants of the field convention of the lattice optimizer: `k` finite, or
`k ≅ 𝕜(Y)` the field of rational functions in finitely many commuting parameters over a finite
field `𝕜`. -/
def ParamField (k : Type) [Field k] : Prop :=
  Finite k ∨ ∃ (𝕜 σ : Type) (_ : Field 𝕜) (_ : Finite 𝕜) (_ : Finite σ),
    Nonempty (k ≃+* FractionRing (MvPolynomial σ 𝕜))

/-- **The common invertible evaluation with parameters**: over a
field of constants of the field convention of the lattice optimizer, invertible affine pencils over
`𝔻` of total order `N` have a common invertible evaluation at some size `ℓ ≤ N + 2` over a finite
extension. -/
def CommonPencilParam : Prop :=
  ∀ (k : Type) [Field k], ParamField k → ∀ (r : ℕ) (κ : Type) [Fintype κ] (m : κ → ℕ)
    (B : (t : κ) → Option (Fin r) → Matrix (Fin (m t)) (Fin (m t)) k),
    (∀ t, IsUnit (evalPencil (B t) (letterD k r))) →
    ∃ (ℓ : ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (Z : Fin r → Matrix (Fin ℓ) (Fin ℓ) K),
      0 < ℓ ∧ ℓ ≤ ∑ t, m t + 2 ∧ ∀ t, IsUnit (pencilAt (B t) Z)

/-- **Parameters in the constants**: the common evaluation over finite fields gives the common
evaluation with parameters. -/
theorem commonPencilParam_of_commonPencil (hP : CommonPencil) : CommonPencilParam := by
  intro k _ hk r κ _ m B hB
  rcases hk with hfin | ⟨𝕜, σ, _, _, _, ⟨e⟩⟩
  · let _ : Fintype k := Fintype.ofFinite k
    exact hP k r κ m B hB
  · obtain ⟨K', _, _, _, y₀, hO, hU⟩ := exists_spec_point e B hB
    obtain ⟨ℓ, K, _, _, _, Z, hℓ, hN, hZ⟩ :=
      hP K' r κ m (fun t => specPencil _ (specComp e y₀) (B t) (hO t)) hU
    have : Finite K := Module.finite_of_finite K'
    obtain ⟨K₁, _, _, _, Z₁, hZ₁⟩ := exists_lift_pencil e y₀ B hO Z hZ
    exact ⟨ℓ, K₁, inferInstance, inferInstance, inferInstance, Z₁, hℓ, hN, hZ₁⟩

/-- The common evaluation with parameters, from the **maximum normalized rank**. -/
theorem commonPencilParam_of_secondRank (hS : SecondRank) : CommonPencilParam :=
  commonPencilParam_of_commonPencil (commonPencil_of_secondRank hS)

end Counting
