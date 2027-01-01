module

public import SchubertCounting.Paper.CountingProbePairBlocksOrders
public import SchubertCounting.Paper.CountingFixedJoinWitnessSplit
public import SchubertCounting.Paper.CountingGaussTransferOrdinaryFraction

/-! # Lemma 8.29: splitting `E` carries `M(𝖷)` to `A_α(𝖷, 𝖸)` and `M(S_X)` to `A_α(S_X, 𝖸)`

Let `R : YAlgebra K m_F m_G h` be the division algebra `E ∋ Y_j` with splitting
`E → Mat_h(Ω)`, and let `M = firstListPencil C α Y` be the pencil (8.30) over `E(π)`.

* `split_generic`: splitting `E(𝖷)` over `Ω(𝖷)` carries `M(𝖷)` to the matrix
  `A_α(𝖷, 𝖸) = scalarOrdinarySquare C α h h` of Theorem 6.12, after the embedding
  `K(𝖷, 𝖸) → Ω(𝖷)` and the regrouping `((r, x), y) ↦ ((r, y), x)` of the coordinates.
* `split_probe`: splitting `E` carries `M(S_X)` to `A_α(S_X, 𝖸)` (8.28), after the embedding
  `secondEmbed` of `K(𝖸)` into `K(𝖷, 𝖸)` and `K(𝖷, 𝖸) → Ω(𝖷)`. In particular the `(r, c)`
  block of size `p` of the split `M(S_X)` is `Id_p ⊗ (M_0)_{r,c} + ∑_i S_{X,i} ⊗ (M_i)_{r,c}`.
* `blockMinOrder_flat`, `blockMinOrder_flat_swap`: by Proposition 5.29(i) (Laurent form,
  `ordL_split_inf`) the minimum entry order of a block of a split matrix is the minimum entry
  order of the block before splitting.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve CentralMultivar BitStep GaussSeries

noncomputable section

attribute [local instance] scalarCoordinateOrder scalarCoordinateWF

variable (K : Type) [Field K]

/-- The map `K[𝖸] → K(𝖷, 𝖸)` sending each entry of the generic second list to itself is
injective. -/
theorem secondEmbed_injective (mF mG h : ℕ) :
    Function.Injective ((algebraMap (MvPolynomial (TensorVars (Fin mF) (Fin mG) h h) K)
      (TensorGenField K (Fin mF) (Fin mG) h h)).comp
        (MvPolynomial.rename (R := K) (Sum.inr :
          FoldedPassiveVar mG h → TensorVars (Fin mF) (Fin mG) h h)).toRingHom) := by
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective (MvPolynomial (TensorVars (Fin mF) (Fin mG) h h) K)
    (TensorGenField K (Fin mF) (Fin mG) h h)).comp
      (MvPolynomial.rename_injective _ Sum.inr_injective)

/-- The embedding `K(𝖸) → K(𝖷, 𝖸)` of the central fractions in the entries of the generic
second list into the field of Theorem 6.12, sending each entry of `𝖸_j` to itself. -/
def secondEmbed (mF mG h : ℕ) :
    Frac K (FoldedPassiveVar mG h) →+* TensorGenField K (Fin mF) (Fin mG) h h :=
  (IsFractionRing.lift (secondEmbed_injective K mF mG h)).comp ordinaryCentralFraction

variable {K}

/-- `secondEmbed` on polynomials in the entries of `𝖸`. -/
theorem secondEmbed_ofPoly (mF mG h : ℕ) (q : MvPolynomial (FoldedPassiveVar mG h) K) :
    secondEmbed K mF mG h (ofPoly (D := K) q) =
      algebraMap (MvPolynomial (TensorVars (Fin mF) (Fin mG) h h) K) _
        (MvPolynomial.rename Sum.inr q) := by
  rw [secondEmbed, RingHom.comp_apply, ordinaryCentralFraction_ofPoly,
    IsFractionRing.lift_algebraMap]
  rfl

/-- `secondEmbed` is the identity on `K`. -/
theorem secondEmbed_const (mF mG h : ℕ) (x : K) :
    secondEmbed K mF mG h (foldedFractionConst x) = algebraMap K _ x := by
  have hx : (foldedFractionConst x : Frac K (FoldedPassiveVar mG h)) =
      ofPoly (D := K) (MvPolynomial.C x) := rfl
  rw [hx, secondEmbed_ofPoly, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

/-- `secondEmbed` sends the generic `𝖸_j` to the generic `𝖸_j` of Theorem 6.12. -/
theorem secondEmbed_var {mF mG h : ℕ} (j : Fin mG) (y y' : Fin h) :
    secondEmbed K mF mG h (scalarCentralTuple K mG h (some j) y y') =
      tensorGenericSecond K mF mG h h j y y' := by
  have hx : scalarCentralTuple K mG h (some j) y y' =
      ofPoly (D := K) (MvPolynomial.X (j, y, y')) := rfl
  rw [hx, secondEmbed_ofPoly, MvPolynomial.rename_X]
  rfl

variable {mF mG h t p : ℕ} (R : YAlgebra K mF mG h)

private theorem mapL_comp_apply {A B C : Type*} [DivisionRing A] [DivisionRing B]
    [DivisionRing C] (f : B →+* C) (g : A →+* B) (x : Laur A) :
    mapL f (mapL g x) = mapL (f.comp g) x :=
  laur_ext fun _ => rfl

private theorem mapL_congr {A B : Type*} [DivisionRing A] [DivisionRing B] {f g : A →+* B}
    (hfg : ∀ a, f a = g a) (x : Laur A) : mapL f x = mapL g x :=
  laur_ext fun j => by rw [coeffL_mapL, coeffL_mapL, hfg]

/-- **Splitting carries `M(𝖷)` to `A_α(𝖷, 𝖸)`.** Splitting `E(𝖷)` over `Ω(𝖷)` and regrouping the
coordinates turns `M(𝖷)` into the image of the matrix `A_α(𝖷, 𝖸)` of Theorem 6.12 under the
embedding `K(𝖷, 𝖸) → Ω(𝖷)`. -/
theorem split_generic (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) :
    (scalarOrdinarySquare C α h h).map (mapL R.toGen) =
      (laurRegularFlat (splitCentralFraction (ι := FoldedPassiveVar mF h) R.split)
        (genEval (firstListPencil C α R.Y) h)).submatrix (scalarSplitIndex (Fin t) (Fin h) h)
        (scalarSplitIndex (Fin t) (Fin h) h) := by
  rw [genEval, firstListPencil,
    scalarCentralTensor_activeX R.split R.const R.split_const _ R.Y]
  unfold scalarOrdinarySquare
  rw [scalarTwoGroupTensor_map, funext R.toGen_first, funext R.toGen_second]
  congr 1
  funext l
  rw [Matrix.map_map]
  congr 1
  funext x
  exact (mapL_comp_apply _ _ x).trans (mapL_congr (fun a => R.toGen_const a) x)

/-- The embedding `K(𝖸) → Ω(𝖷)` through `K(𝖷, 𝖸)`. -/
def midEmbed : Frac K (FoldedPassiveVar mG h) →+* RationalVarField R.Ω (FoldedPassiveVar mF h) :=
  R.toGen.comp (secondEmbed K mF mG h)

private theorem midEmbed_const (x : K) :
    midEmbed R (foldedFractionConst x) = algebraMap R.Ω _ (R.const x) := by
  rw [midEmbed, RingHom.comp_apply, secondEmbed_const, R.toGen_const]

private theorem midEmbed_var (l : Option (Fin mG)) (y y' : Fin h) :
    midEmbed R (scalarCentralTuple K mG h l y y') =
      algebraMap R.Ω _ (optLetter (fun j => R.split (R.Y j)) l y y') := by
  cases l with
  | none =>
    by_cases hy : y = y'
    · subst hy
      simp [scalarCentralTuple, optLetter]
    · simp [scalarCentralTuple, optLetter, hy]
  | some j =>
    rw [midEmbed, RingHom.comp_apply, secondEmbed_var]
    exact congrFun (congrFun (R.toGen_second j) y) y'

/-- **Splitting carries `M(S_X)` to `A_α(S_X, 𝖸)`.** Splitting `E` turns `M(S_X)` into
`A_α(S_X, 𝖸)`, both regarded over `Ω(𝖷)`: the `(r, c)` block of size `p` of the split `M(S_X)`
is `Id_p ⊗ (M_0)_{r,c} + ∑_i S_{X,i} ⊗ (M_i)_{r,c}`. -/
theorem split_probe (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K) :
    (laurRegularFlat R.split (tensMat (firstListPencil C α R.Y) (optLetter SX))).map
        (mapL (algebraMap R.Ω (RationalVarField R.Ω (FoldedPassiveVar mF h)))) =
      (midPencil C α SX h).map (mapL (midEmbed R)) := by
  rw [firstListPencil, ← evalDivisionPencil_passiveXCoeffs _ (optLetter SX) rfl R.Y,
    laurRegularFlat_evalDivisionPencil R.split (algebraMap K R.E) R.const R.split_const]
  refine Matrix.ext fun ⟨⟨r, i⟩, y⟩ ⟨⟨c, j⟩, y'⟩ => ?_
  simp only [midPencil, genEval, letterTensorLaur, divisionPencilTensor, Matrix.map_apply,
    Matrix.submatrix_apply, map_sum, map_mul, mapL_C, pairIndex, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, fixedXPencil, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [midEmbed_var, mapL_comp_apply, mapL_comp_apply]
  congr 1
  exact mapL_congr (fun a => (midEmbed_const R a).symm) _

end

end Counting.ProbePair
