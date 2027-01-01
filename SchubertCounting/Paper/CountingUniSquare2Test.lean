module

public import SchubertCounting.Paper.CountingUniSquarePi
public import SchubertCounting.Paper.CountingUniSquare2Generic

/-! # The square test at generic matrices (Proposition 7.40, (7.41), (7.42))

For the choices `D` of Construction 7.36 (`m₀ = l + 1` letters, size bound `s`), the tuple
`T = D.tuple` of `m₀ - 1` matrices of size `h_* = D.size`, an affine pencil `A` of size `a ≤ s`
and a positive multiple `h` of `h_*`, let `𝖦 = uniGeneric E l h` be the tuple of `m₀ - 1` generic
`h × h` matrices. Then (i) `A(𝖦)` is invertible over `𝔅(𝖦)`, (ii) `A(T)` is invertible and
(iii) `A` admits no shrunk subspace in `𝔅_F^a` are equivalent (`full_test_generic`), and the same
holds over `𝔅(π)` (`full_test_generic_pi`). `tuple_iff_generic` and `tuple_iff_generic_pi`
state (i) ⇔ (ii) for all `a ≤ s`, all `A` and all such `h`.

The steps of (iii) ⇒ (ii):

* (7.41) `normalized_square_eval`: `A_sq(β) (Id_a ⊗ Q_0(β)⁻¹) = A_0 ⊗ Id_{b_r} +
  ∑_{i ≥ 1} A_i ⊗ Q_i(β) Q_0(β)⁻¹`;
* (7.42) `restricted_square_eval`: `A_0 ⊗ Id_{h_*} + ∑_{i ≥ 1} A_i ⊗ ρ_*(Q_i(β) Q_0(β)⁻¹) = A(T)`;

combined with Lemma 7.27 and Lemma 7.35 in `UniSquareData.tuple_of_rect`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Module SkewFields UniSquare

namespace UniSquareData

variable {K F L M : Type} [Field K] [Field F] [Field L] [Field M] [Fintype K]
  [Algebra K F] [Algebra F L] [Algebra F M] [Algebra L M] [Algebra K M]
  [Fintype F] [Finite L] [Finite M] [IsScalarTower F L M] {s l : ℕ}
  (D : UniSquareData K F L M s l)

section Normalize

variable {E : Type*} [DivisionRing E] [Algebra M E]

/-- **(7.41).** Over `E = 𝔅_{F^{(d_z)}}`, right multiplication of
`A_sq(β) = ∑_{i=0}^{m₀-1} A_i ⊗ Q_i(β)` by `Id_a ⊗ Q_0(β)⁻¹` gives
`A_0 ⊗ Id_{b_r} + ∑_{i=1}^{m₀-1} A_i ⊗ Q_i(β) Q_0(β)⁻¹`. -/
theorem normalized_square_eval (hs : 0 < s) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) :
    tensMat (foldedHomCoeffs A) D.homog *
        foldedRepeatHom ((Ring.inverse (D.homog 0)).map (algebraMap M E)) =
      tensMat A (optLetter fun i => D.homog i.succ * Ring.inverse (D.homog 0)) := by
  let Q := Ring.inverse (D.homog 0)
  have hQ₀ : D.homog 0 * Q = 1 := Ring.mul_inverse_cancel _ (D.homog_zero_isUnit hs)
  have he : tensMat A (optLetter D.affine) =
      tensMat (foldedHomCoeffs A) (fun i => D.homog i * Q) := by
    refine Matrix.ext fun p q => ?_
    unfold tensMat
    rw [Fintype.sum_option, Fin.sum_univ_succ]
    simp [optLetter, affine, foldedHomCoeffs, Q, hQ₀]
  have he' : tensMat (foldedHomCoeffs A) (fun i => D.homog i * Q) =
      tensMat (foldedHomCoeffs A) D.homog * foldedRepeatHom (Q.map (algebraMap M E)) := by
    rw [← foldedBlocks_eq_tensMat, ← foldedBlocks_eq_tensMat _ D.homog,
      foldedBlocks_mul_right]
    simp only [Matrix.map_mul]
  exact (he.trans he').symm

end Normalize

omit [Finite M] [IsScalarTower F L M] in
/-- **(7.42).** By Construction 7.36,
`A_0 ⊗ Id_{h_*} + ∑_{i=1}^{m₀-1} A_i ⊗ ρ_*(Q_i(β) Q_0(β)⁻¹) = A(T)`. -/
theorem restricted_square_eval {E : Type*} [DivisionRing E] [Algebra K E] {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) :
    tensMat A (optLetter fun i =>
        regularSubMatrix D.basis (D.homog i.succ * Ring.inverse (D.homog 0))) =
      tensMat A (optLetter D.tuple) :=
  rfl

variable {E E₀ E₂ : Type*} [DivisionRing E] [DivisionRing E₀] [DivisionRing E₂]
  [Algebra K E] [Algebra F E₀] [Algebra F E₂] [Algebra L E₂] [Algebra M E₂]
  [IsScalarTower F L E₂] [IsScalarTower L M E₂]

/-- **Proposition 7.40.** Let `T` be the tuple of Construction 7.36 (size `h_*`) and `A` an
affine pencil of size `a ≤ s` over `𝔅 = E`, finite-dimensional over its center, with
`E₀ = 𝔅_F`, `E₂ = 𝔅_{F^{(d_z)}}`, the inclusions `e₀`, `g`, the basis condition `hb` and the
Frobenius `ρ = id ⊗ Frob` of `E₂`. Let `h` be a positive multiple of `h_*` and `𝖦` the tuple of
`m₀ - 1` generic `h × h` matrices. Then (i) `A(𝖦)` is invertible over `𝔅(𝖦)` iff (ii) `A(T)` is
invertible, and (ii) iff (iii) for every right subspace `U ⊆ 𝔅_F^a`, `dim (∑_i A_i U) ≥ dim U`. -/
theorem full_test_generic [FiniteDimensional (Subring.center E) E]
    [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (ha : a ≤ s) {h : ℕ} (hh : 0 < h)
    (hdiv : D.size ∣ h) :
    (IsUnit (uniEval foldedFractionConst A (uniGeneric E l h)) ↔
        IsUnit (tensMat A (optLetter D.tuple))) ∧
      (IsUnit (tensMat A (optLetter D.tuple)) ↔ ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
        finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum (fun i => (A i).map e₀) U)) :=
  D.full_square_test hs e₀ g hg he hb ρ hρM hρ hρg A ha hh hdiv

/-- **Proposition 7.40**, (i) ⇔ (ii) for the tuple `T` of Construction 7.36: for every affine
pencil `A` of size `a ≤ s` over `𝔅` in `m₀ - 1` variables and every positive multiple `h` of
`h_*`, `A(T)` is invertible iff `A(𝖦)` is invertible for the generic `h × h` tuple `𝖦`. -/
theorem tuple_iff_generic [FiniteDimensional (Subring.center E) E]
    [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) :
    ∀ a, a ≤ s → ∀ A : Option (Fin l) → Matrix (Fin a) (Fin a) E, ∀ h, 0 < h → D.size ∣ h →
      (IsUnit (tensMat A (optLetter D.tuple)) ↔
        IsUnit (uniEval foldedFractionConst A (uniGeneric E l h))) :=
  fun _ ha A _ hh hdiv => (D.full_test_generic hs e₀ g hg he hb ρ hρM hρ hρg A ha hh hdiv).1.symm

section Pi

attribute [local instance] foldedFractionAlgebra

/-- **Proposition 7.40** over `𝔅(π) = Frac E Unit`. Under the hypotheses of
`full_test_generic` for `𝔅`, `𝔅_F` and `𝔅_{F^{(d_z)}}`, for an affine pencil `A` of size
`a ≤ s` over `𝔅(π)` and a positive multiple `h` of `h_*`: (i) `A(𝖦)` is invertible over
`𝔅(π)(𝖦)` iff (ii) `A(T)` is invertible, iff (iii) no shrunk subspace in `𝔅_F(π)^a`. -/
theorem full_test_generic_pi [FiniteDimensional (Subring.center E) E]
    [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) {a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) (Frac E Unit)) (ha : a ≤ s) {h : ℕ}
    (hh : 0 < h) (hdiv : D.size ∣ h) :
    (IsUnit (uniEval foldedFractionConst A (uniGeneric (Frac E Unit) l h)) ↔
        IsUnit (tensMat A (optLetter D.tuple))) ∧
      (IsUnit (tensMat A (optLetter D.tuple)) ↔
        ∀ U : Submodule (Frac E₀ Unit)ᵐᵒᵖ (Fin a → Frac E₀ Unit),
          finrank (Frac E₀ Unit)ᵐᵒᵖ U ≤
            finrank (Frac E₀ Unit)ᵐᵒᵖ (imgSum (fun i => (A i).map (mapCoeffs e₀)) U)) :=
  D.full_square_test_pi hs e₀ g hg he hb ρ hρM hρ hρg A ha hh hdiv

/-- **Proposition 7.40** over `𝔅(π)`, (i) ⇔ (ii): for every affine pencil `A` of size `a ≤ s`
over `𝔅(π)` and every positive multiple `h` of `h_*`, `A(T)` is invertible iff `A(𝖦)` is. -/
theorem tuple_iff_generic_pi [FiniteDimensional (Subring.center E) E]
    [FiniteDimensional (Subring.center E₀) E₀] (hs : 0 < s)
    (e₀ : E →+* E₀) (g : E₀ →+* E₂) (hg : ∀ x : F, g (algebraMap F E₀ x) = algebraMap F E₂ x)
    (he : ∀ x : K, g (e₀ (algebraMap K E x)) = algebraMap M E₂ (algebraMap K M x))
    (hb : Function.Bijective fun v : Fin D.d → E =>
      ∑ j, algebraMap M E₂ (D.basis j) * g (e₀ (v j)))
    (ρ : E₂ →+* E₂) (hρM : ∀ x : M, ρ (algebraMap M E₂ x) = algebraMap M E₂ (frob F M x))
    (hρ : ρ^[foldedOrbitCount s (l + 1)] = id) (hρg : ∀ x, ρ (g x) = g x) :
    ∀ a, a ≤ s → ∀ A : Option (Fin l) → Matrix (Fin a) (Fin a) (Frac E Unit), ∀ h, 0 < h →
      D.size ∣ h → (IsUnit (tensMat A (optLetter D.tuple)) ↔
        IsUnit (uniEval foldedFractionConst A (uniGeneric (Frac E Unit) l h))) :=
  fun _ ha A _ hh hdiv =>
    (D.full_test_generic_pi hs e₀ g hg he hb ρ hρM hρ hρg A ha hh hdiv).1.symm

end Pi

end UniSquareData

end Counting
