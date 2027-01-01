module

public import SchubertCounting.Paper.CountingUniSquareTest
public import SchubertCounting.Paper.CountingUniSquareFracBasis

/-! # The universal square test over `𝔅(π)` (Proposition 7.40, last clause)

The equivalence of Proposition 7.40 holds with `𝔅(π) = Frac 𝔅 Unit` in place of `𝔅`, with the
same tuple `T`. By Lemma 5.28 `𝔅(π)` and `𝔅_F(π)` are finite-dimensional over their centers
(`frac_center_finiteDimensional`); localization commutes with extension of scalars, so
`𝔅(π) ⊗_K F^{(d_z)} = 𝔅_{F^{(d_z)}}(π)` (`frac_basis_bijective`); the inclusions and the
Frobenius extend coefficientwise (`mapCoeffs`). The central scalars act on `Frac _ Unit` through
the constants (`foldedFractionAlgebra`).
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module SkewFields UniSquare

attribute [local instance] foldedFractionAlgebra

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}
  (D : UniSquareData K F L M s l)

variable {E E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

private theorem mapCoeffs_iterate (ρ : E₂ →+* E₂) (n : ℕ) (x : Frac E₂ Unit) :
    (mapCoeffs ρ)^[n] x = mapCoeffs (ρ ^ n) x := by
  induction n with
  | zero =>
    change x = mapCoeffs (RingHom.id E₂) x
    rw [foldedFraction_map_id, RingHom.id_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    change ((mapCoeffs ρ).comp (mapCoeffs (ρ ^ n))) x = mapCoeffs (ρ.comp (ρ ^ n)) x
    rw [foldedFraction_map_comp]

/-- **Proposition 7.40** for `𝔅(π)`. Under the hypotheses of `full_square_test` for `𝔅`, `𝔅_F`
and `𝔅_{F^{(d_z)}}`, the same three conditions are equivalent for an affine pencil `A` of size
`a ≤ s` over `𝔅(π) = Frac E Unit`, with `𝔅_F(π) = Frac E₀ Unit` in (iii) and the same tuple. -/
theorem full_square_test_pi [FiniteDimensional (Subring.center E) E]
    [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) (Frac E Unit)) (ha : a ≤ s) {h : ℕ}
    (hh : 0 < h) (hdiv : D.size ∣ h) :
    (IsUnit (sqGeneric A h) ↔ IsUnit (tensMat A (optLetter D.tuple))) ∧
      (IsUnit (tensMat A (optLetter D.tuple)) ↔
        ∀ U : Submodule (Frac E₀ Unit)ᵐᵒᵖ (Fin a → Frac E₀ Unit),
          finrank (Frac E₀ Unit)ᵐᵒᵖ U ≤
            finrank (Frac E₀ Unit)ᵐᵒᵖ (imgSum (fun i => (A i).map (mapCoeffs e₀)) U)) := by
  have _ : FiniteDimensional (Subring.center (Frac E Unit)) (Frac E Unit) :=
    frac_center_finiteDimensional
  have _ : FiniteDimensional (Subring.center (Frac E₀ Unit)) (Frac E₀ Unit) :=
    frac_center_finiteDimensional
  have _ := IsScalarTower.of_algebraMap_eq (R := F) (S := L) (A := Frac E₂ Unit) fun x => by
    change foldedFractionConst (algebraMap F E₂ x) =
      foldedFractionConst (algebraMap L E₂ (algebraMap F L x))
    rw [IsScalarTower.algebraMap_apply F L E₂]
  have _ := IsScalarTower.of_algebraMap_eq (R := L) (S := M) (A := Frac E₂ Unit) fun x => by
    change foldedFractionConst (algebraMap L E₂ x) =
      foldedFractionConst (algebraMap M E₂ (algebraMap L M x))
    rw [IsScalarTower.algebraMap_apply L M E₂]
  have hg' (x : F) : mapCoeffs g (algebraMap F (Frac E₀ Unit) x) =
      algebraMap F (Frac E₂ Unit) x := by
    change mapCoeffs g (foldedFractionConst (algebraMap F E₀ x)) =
      foldedFractionConst (algebraMap F E₂ x)
    rw [foldedFraction_map_const, hg]
  have he' (x : K) : mapCoeffs g (mapCoeffs e₀ (algebraMap K (Frac E Unit) x)) =
      algebraMap M (Frac E₂ Unit) (algebraMap K M x) := by
    change mapCoeffs g (mapCoeffs e₀ (foldedFractionConst (algebraMap K E x))) =
      foldedFractionConst (algebraMap M E₂ (algebraMap K M x))
    rw [foldedFraction_map_const, foldedFraction_map_const, he]
  have hb' : Function.Bijective fun v : Fin D.d → Frac E Unit =>
      ∑ j, algebraMap M (Frac E₂ Unit) (D.basis j) * mapCoeffs g (mapCoeffs e₀ (v j)) := by
    have hbs := frac_basis_bijective (ν := Unit) (u := fun j => algebraMap M E₂ (D.basis j))
      (e := g.comp e₀) (fun _ x => Algebra.commutes _ x) hb
    have heq : (fun v : Fin D.d → Frac E Unit =>
        ∑ j, algebraMap M (Frac E₂ Unit) (D.basis j) * mapCoeffs g (mapCoeffs e₀ (v j))) =
        ⇑(basisSum (fun j => foldedFractionConst (ι := Unit) (algebraMap M E₂ (D.basis j)))
          (mapCoeffs (g.comp e₀))) := by
      funext v
      change _ = ∑ j, _ * mapCoeffs (g.comp e₀) (v j)
      simp only [foldedFraction_map_comp, RingHom.comp_apply]
      rfl
    rw [heq]
    exact hbs
  have hρM' (x : M) : mapCoeffs ρ (algebraMap M (Frac E₂ Unit) x) =
      algebraMap M (Frac E₂ Unit) (frob F M x) := by
    change mapCoeffs ρ (foldedFractionConst (algebraMap M E₂ x)) =
      foldedFractionConst (algebraMap M E₂ (frob F M x))
    rw [foldedFraction_map_const, hρM]
  have hρ' : (mapCoeffs (ι := Unit) ρ)^[foldedOrbitCount s (l + 1)] = id := by
    have hpow : ρ ^ foldedOrbitCount s (l + 1) = RingHom.id E₂ :=
      RingHom.ext fun y => by rw [RingHom.coe_pow, hρ]; rfl
    funext x
    rw [mapCoeffs_iterate, hpow, foldedFraction_map_id]
    rfl
  have hρg' (x : Frac E₀ Unit) : mapCoeffs ρ (mapCoeffs g x) = mapCoeffs g x := by
    have hc : ρ.comp g = g := RingHom.ext hρg
    rw [← RingHom.comp_apply, ← foldedFraction_map_comp, hc]
  exact D.full_square_test hs (mapCoeffs e₀) (mapCoeffs g) hg' he' hb' (mapCoeffs ρ) hρM' hρ'
    hρg' A ha hh hdiv

end UniSquareData

end Counting
