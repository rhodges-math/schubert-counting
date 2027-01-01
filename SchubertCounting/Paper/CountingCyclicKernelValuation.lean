module

public import SchubertCounting.Paper.CountingCyclicKernelDeform
public import SchubertCounting.Paper.CountingSquareTestGeneric
public import SchubertCounting.Paper.CountingGaussValuation

/-! # The valuations `ord_z` and `ord_{z-1}` of `E(z)`

For a division ring `E`, `E(z)` is the division ring of right fractions `Frac E Unit` of the
polynomials in one central indeterminate `z`.

* `cycTrivVal E` is the trivial valuation of `E`;
* `cycOrdZ E` is `ord_z`, the Gauss valuation of Lemma 5.4 that is trivial on nonzero constants
  and assigns value one to `z` (`cycOrdZ_const`, `cycOrdZ_var`); a coefficient endomorphism
  fixing `z` preserves it (`cycOrdZ_mapCoeffs`);
* `cycOrdOne E` is `ord_{z-1}`, the same Gauss valuation in the variable `z - 1`, i.e. `ord_z`
  after the translation `z ↦ z + 1` (`cycShift`): it is trivial on nonzero constants
  (`cycOrdOne_const`). A polynomial `f` of degree at
  most one is integral for `ord_{z-1}`, with reduction `f(1)` (`cycOrdOne_frac`).
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix Polynomial SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

variable (E : Type*) [DivisionRing E]

/-- The trivial valuation of a division ring, with values in `ℤ ∪ {+∞}`. -/
def cycTrivVal : AddValuation E (WithTop ℤ) :=
  AddValuation.of (fun x : E =>
    open scoped Classical in
    if x = 0 then ⊤ else 0)
    (by simp)
    (by simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · subst x
        simp
      by_cases hy : y = 0
      · subst y
        simp
      simp only [ite_eq_right hx, ite_eq_right hy, min_self]
      split_ifs <;> simp)
    (by
      classical
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp [hx, hy, mul_ne_zero hx hy])

variable {E}

/-- The trivial valuation vanishes on nonzero elements. -/
theorem cycTrivVal_of_ne {x : E} (hx : x ≠ 0) : cycTrivVal E x = 0 := by
  classical
  change (if x = 0 then (⊤ : WithTop ℤ) else 0) = 0
  rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]

/-- The trivial valuation is nonnegative. -/
theorem cycTrivVal_nonneg (x : E) : 0 ≤ cycTrivVal E x := by
  by_cases hx : x = 0
  · rw [hx, AddValuation.map_zero]
    exact le_top
  · rw [cycTrivVal_of_ne hx]

variable (E)

/-- **`ord_z`**: the Gauss valuation of `E(z)` (Lemma 5.4) trivial on nonzero constants and
assigning value one to `z`. -/
def cycOrdZ : AddValuation (Frac E Unit) (WithTop ℤ) :=
  CentralMultivar.weightedGaussFrac (cycTrivVal E) (gaussWeight fun _ : Unit => (1 : ℤ))

variable {E}

/-- `ord_z` restricts to the trivial valuation on constants. -/
theorem cycOrdZ_const (c : E) : cycOrdZ E (foldedFractionConst c) = cycTrivVal E c := by
  change CentralMultivar.weightedGaussFrac _ _ (ofPoly (gaussConst c)) = _
  rw [CentralMultivar.weightedGaussFrac_ofPoly]
  exact gaussValuation_const (cycTrivVal E) (fun _ : Unit => (1 : ℤ)) c

/-- `ord_z(z) = 1`. -/
theorem cycOrdZ_var : cycOrdZ E (sqVar : Frac E Unit) = 1 := by
  change CentralMultivar.weightedGaussFrac _ _ (ofPoly (gaussVar ())) = _
  rw [CentralMultivar.weightedGaussFrac_ofPoly]
  exact gaussValuation_var (cycTrivVal E) (fun _ : Unit => (1 : ℤ)) ()

private theorem cycOrdZ_ofPoly_map (ρ : E →+* E) (p : Polys E Unit) :
    cycOrdZ E (ofPoly (AddMonoidAlgebra.mapRingHom (Unit →₀ ℕ) ρ p)) = cycOrdZ E (ofPoly p) := by
  simp only [cycOrdZ, CentralMultivar.weightedGaussFrac_ofPoly]
  have hs : (AddMonoidAlgebra.mapRingHom (Unit →₀ ℕ) ρ p).coeff.support = p.coeff.support := by
    ext e
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom,
      map_ne_zero_iff ρ ρ.injective]
  rw [CentralMultivar.weightedGauss, CentralMultivar.weightedGauss, hs]
  refine Finset.inf_congr rfl fun e he => ?_
  have h1 : p.coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  have h2 : ρ (p.coeff e) ≠ 0 := (map_ne_zero_iff ρ ρ.injective).mpr h1
  rw [CentralMultivar.weightedTerm, CentralMultivar.weightedTerm,
    AddMonoidAlgebra.coeff_mapRingHom, cycTrivVal_of_ne h1, cycTrivVal_of_ne h2]

/-- A coefficient endomorphism fixing `z` preserves `ord_z`. -/
theorem cycOrdZ_mapCoeffs (ρ : E →+* E) (x : Frac E Unit) :
    cycOrdZ E (mapCoeffs ρ x) = cycOrdZ E x := by
  obtain ⟨p, q, -, hx, -⟩ := CentralMultivar.weightedGauss_rightFractions (cycTrivVal E)
    (gaussWeight fun _ : Unit => (1 : ℤ)) x
  rw [hx, map_mul, map_inv₀, mapCoeffs_ofPoly, mapCoeffs_ofPoly, AddValuation.map_mul,
    AddValuation.map_inv, AddValuation.map_mul, AddValuation.map_inv, cycOrdZ_ofPoly_map,
    cycOrdZ_ofPoly_map]

/-- The translation constant `1` lies in the center of `E`. -/
theorem cycOne_center : ∀ _ : Unit, (1 : E) ∈ Subring.center E :=
  fun _ => Subring.one_mem _

variable (E)

/-- The translation `z ↦ z + 1` of `E(z)`. -/
def cycShift : Frac E Unit →+* Frac E Unit := sqTranslate (fun _ => (1 : E)) cycOne_center

/-- **`ord_{z-1}`**: the Gauss valuation of `E(z)` in the variable `z - 1`, trivial on nonzero
constants and assigning value one to `z - 1`. -/
def cycOrdOne : AddValuation (Frac E Unit) (WithTop ℤ) := (cycOrdZ E).comap (cycShift E)

variable {E}

/-- The translation fixes the constants. -/
theorem cycShift_const (c : E) : cycShift E (foldedFractionConst c) = foldedFractionConst c := by
  change sqTranslate _ _ (ofPoly (AddMonoidAlgebra.single 0 c)) =
    ofPoly (AddMonoidAlgebra.single 0 c)
  rw [sqTranslate_ofPoly, sqTranslatePoly_const]

/-- The translation sends `z` to `z + 1`. -/
theorem cycShift_var : cycShift E (sqVar : Frac E Unit) = sqVar + 1 := by
  change sqTranslate _ _ (ofPoly (AddMonoidAlgebra.single (Finsupp.single () 1) 1)) = _
  rw [sqTranslate_ofPoly, sqTranslatePoly_var, map_add]
  change sqVar + foldedFractionConst (1 : E) = _
  rw [map_one]

/-- `ord_{z-1}` is `ord_z` after the translation `z ↦ z + 1`. -/
theorem cycOrdOne_apply (x : Frac E Unit) : cycOrdOne E x = cycOrdZ E (cycShift E x) := rfl

/-- `ord_{z-1}` restricts to the trivial valuation on constants. -/
theorem cycOrdOne_const (c : E) : cycOrdOne E (foldedFractionConst c) = cycTrivVal E c := by
  rw [cycOrdOne_apply, cycShift_const, cycOrdZ_const]

/-- A polynomial `f` of degree at most one is integral for `ord_{z-1}`, and its reduction is
its value `f(1)`: `ord_{z-1}(f - f(1)) > 0`. -/
theorem cycOrdOne_frac (f : E[X]) (hf : f.natDegree ≤ 1) :
    0 ≤ cycOrdOne E (cycFrac E f) ∧
      0 < cycOrdOne E (cycFrac E f - foldedFractionConst (f.eval 1)) := by
  have hf' := eq_X_add_C_of_natDegree_le_one hf
  set c₁ := f.coeff 1
  set c₀ := f.coeff 0
  have he : f.eval 1 = c₁ + c₀ := by
    rw [hf']
    simp
  have hs : cycShift E (cycFrac E f) =
      foldedFractionConst c₁ * sqVar + foldedFractionConst (c₁ + c₀) := by
    rw [hf']
    simp only [map_add, map_mul, cycFrac_C, cycFrac_X, cycShift_const, cycShift_var]
    rw [mul_add, mul_one, add_assoc]
  have hd : cycShift E (cycFrac E f - foldedFractionConst (f.eval 1)) =
      foldedFractionConst c₁ * sqVar := by
    rw [map_sub, hs, cycShift_const, he, add_sub_cancel_right]
  have hv : 1 ≤ cycOrdZ E (foldedFractionConst c₁ * sqVar) := by
    rw [AddValuation.map_mul, cycOrdZ_const, cycOrdZ_var]
    exact le_add_of_nonneg_left (cycTrivVal_nonneg c₁)
  refine ⟨?_, ?_⟩
  · rw [cycOrdOne_apply, hs]
    refine le_trans (le_min ?_ ?_) (AddValuation.map_add _ _ _)
    · exact zero_le_one.trans hv
    · rw [cycOrdZ_const]
      exact cycTrivVal_nonneg _
  · rw [cycOrdOne_apply, hd]
    exact zero_lt_one.trans_le hv

end

end Counting
