module

public import SchubertCounting.Paper.CountingSpanGenericFiber
public import SchubertCounting.Paper.CountingGaussTransferFraction
public import SchubertCounting.Paper.CountingGaussTransferNorm

/-! # The real-valued Gauss valuation on the geometric generic target -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

open Classical in
/-- The coefficient field with value zero on every nonzero element. -/
noncomputable def genericCoefficientValue (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : AddValuation ℂ (WithTop Γ) :=
  AddValuation.of (fun a => if a = 0 then ⊤ else 0) (by simp) (by simp)
    (fun a b => by
      by_cases ha : a = 0
      · subst a
        simp
      by_cases hb : b = 0
      · subst b
        simp
      simp only [ha, hb, ↓reduceIte, min_self]
      split_ifs <;> simp)
    (fun a b => by
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      simp [ha, hb, mul_ne_zero ha hb])

/-- The value of a nonzero coefficient is zero. -/
theorem genericCoefficientValue_ne_zero {c : ℂ} (hc : c ≠ 0) :
    genericCoefficientValue Γ c = 0 := by
  change (if c = 0 then ⊤ else 0) = 0
  simp [hc]

/-- The additive monomial weight associated with a family of variable weights. -/
noncomputable def genericMonomialWeight {σ : Type*} (ω : σ → Γ) : (σ →₀ ℕ) →+ Γ :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun a : ℕ => a • ω i
      map_zero' := zero_nsmul _
      map_add' := fun a b => add_nsmul (ω i) a b }

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
/-- A single variable has exactly its prescribed weight. -/
@[simp] theorem genericMonomialWeight_single {σ : Type*} (ω : σ → Γ) (i : σ) :
    genericMonomialWeight ω (Finsupp.single i 1) = ω i := by
  simp [genericMonomialWeight]

variable {n : ℕ}

/-- The weighted Gauss valuation on the rational field in the generic target entries. -/
noncomputable def genericTargetValuation (ω : LowerPos n → Γ) :
    AddValuation (GenericTargetField n) (WithTop Γ) :=
  weightedGaussFrac (genericCoefficientValue Γ) (genericMonomialWeight ω)

/-- In the rational field each coordinate variable has its prescribed value. -/
theorem genericTargetValuation_variable (ω : LowerPos n → Γ) (e : LowerPos n) :
    genericTargetValuation ω (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n)
      (X e)) = ↑(ω e) := by
  classical
  unfold genericTargetValuation
  rw [weightedGaussFrac_algebraMap, weightedGauss, support_X, Finset.inf_singleton, weightedTerm,
    coeff_X_same, AddValuation.map_one, zero_add, genericMonomialWeight_single]

/-- The generic target vanishes strictly above the diagonal. -/
theorem geometricGenericTarget_lower {i j : Fin n} (hij : i < j) :
    geometricGenericTarget n i j = 0 := by simp [geometricGenericTarget, not_le_of_gt hij]

/-- Every lower entry of the geometric generic target is nonzero. -/
theorem geometricGenericTarget_ne_zero {i j : Fin n} (hji : j ≤ i) :
    geometricGenericTarget n i j ≠ 0 := by
  change (if h : j ≤ i then genericTargetPolynomialMap n (X (LowerPos.mk i j h)) else 0) ≠ 0
  rw [dite_eq_left hji]
  exact (map_ne_zero_iff _ (genericTargetPolynomialMap_injective n)).mpr (X_ne_zero _)

/-- The chosen extension of the real-valued Gauss valuation to the geometric generic field. -/
noncomputable def geometricGenericValuation (ω : LowerPos n → ℝ) :
    AddValuation (GenericTargetClosure n) (WithTop ℝ) :=
  (exists_real_addVal_extension (E := GenericTargetClosure n) (genericTargetValuation ω)).choose

/-- The geometric generic valuation agrees with its base valuation. -/
theorem geometricGenericValuation_base (ω : LowerPos n → ℝ) (x : GenericTargetField n) :
    geometricGenericValuation ω (algebraMap (GenericTargetField n) (GenericTargetClosure n) x) =
      genericTargetValuation ω x :=
  (exists_real_addVal_extension (E := GenericTargetClosure n)
    (genericTargetValuation ω)).choose_spec.1 x

/-- The lower entries of the geometric generic target have the assigned real values. -/
theorem geometricGenericValuation_target (ω : LowerPos n → ℝ) (e : LowerPos n) :
    geometricGenericValuation ω (geometricGenericTarget n e.row e.col) = ↑(ω e) := by
  rw [geometricGenericTarget_apply]
  change geometricGenericValuation ω
    (algebraMap (GenericTargetField n) (GenericTargetClosure n)
      (algebraMap (MvPolynomial (LowerPos n) ℂ) (GenericTargetField n) (X e))) = _
  rw [geometricGenericValuation_base, genericTargetValuation_variable]

/-- The target values are unchanged when read as finite real values. -/
theorem geometricGenericValuation_target_val0 (ω : LowerPos n → ℝ) :
    (fun e : LowerPos n =>
      val0 (geometricGenericValuation ω) (geometricGenericTarget n e.row e.col)) = ω := by
  funext e
  rw [val0, geometricGenericValuation_target]
  rfl

end Counting
