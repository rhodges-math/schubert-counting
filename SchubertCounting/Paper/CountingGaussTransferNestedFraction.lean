module

public import SchubertCounting.Paper.CountingGaussTransferMarkedEndpoint
public import SchubertCounting.Paper.CountingGaussTransferCommFraction
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Combine a rational coefficient field and its central variables in a
single rational field, keeping the two variable families independent. -/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial

variable {F σ τ : Type*} [Field F]

local notation "P" => MvPolynomial (σ ⊕ τ) F
local notation "C₀" => MvPolynomial τ F
local notation "C₁" => FractionRing (MvPolynomial τ F)
local notation "N" => MvPolynomial σ (FractionRing (MvPolynomial τ F))
local notation "RF" => FractionRing (MvPolynomial (σ ⊕ τ) F)
local notation "NF" => FractionRing (MvPolynomial σ (FractionRing (MvPolynomial τ F)))

/-- View one set of variables as part of the rational coefficient field. -/
noncomputable def flatPolynomialToNested : P →+* N :=
  (MvPolynomial.map (algebraMap C₀ C₁)).comp (sumAlgEquiv F σ τ).toRingHom

/-- The rational extension of the polynomial inclusion into the nested field. -/
noncomputable def flatToNested : RF →+* NF :=
  IsFractionRing.lift (g := (algebraMap N NF).comp flatPolynomialToNested)
    ((FaithfulSMul.algebraMap_injective N NF).comp
      ((MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective C₀ C₁)).comp
        (sumAlgEquiv F σ τ).injective))

/-- On polynomials, the map to the nested field is the nesting of the variables. -/
@[simp] theorem flatToNested_algebraMap (p : P) :
    flatToNested (algebraMap P RF p) = algebraMap N NF (flatPolynomialToNested p) := by
  exact IsFractionRing.lift_algebraMap _ _

/-- Include the rational coefficient variables and then append the independent
central variables. -/
noncomputable def nestedPolynomialToFlat : N →+* RF :=
  MvPolynomial.eval₂Hom (renameFraction Sum.inr Sum.inr_injective)
    (fun i => algebraMap P RF (MvPolynomial.X (Sum.inl i)))

private theorem flatToNested_central (i : σ) :
    flatToNested (algebraMap P RF (X (Sum.inl i))) = algebraMap N NF (X i) := by
  simp [flatPolynomialToNested]

private theorem flatToNested_coefficient (x : C₁) :
    flatToNested (renameFraction Sum.inr Sum.inr_injective x) =
      algebraMap N NF (MvPolynomial.C x) := by
  have he : (flatToNested (F := F) (σ := σ) (τ := τ)).comp
      (renameFraction Sum.inr Sum.inr_injective) =
      (algebraMap N NF).comp MvPolynomial.C := by
    apply IsFractionRing.ringHom_ext (A := C₀)
    intro p
    simp only [RingHom.comp_apply, renameFraction_algebraMap, flatToNested_algebraMap,
        flatPolynomialToNested]
    congr 1
    have hp := DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := F) (S₁ := σ) (S₂ := τ)) p
    change sumAlgEquiv F σ τ (rename Sum.inr p) = MvPolynomial.C p at hp
    change MvPolynomial.map (algebraMap C₀ C₁) (sumAlgEquiv F σ τ (rename Sum.inr p)) = _
    rw [hp, MvPolynomial.map_C]
  exact DFunLike.congr_fun he x

private theorem flatToNested_nestedPolynomial (p : N) :
    flatToNested (nestedPolynomialToFlat p) = algebraMap N NF p := by
  have he : (flatToNested (F := F) (σ := σ) (τ := τ)).comp nestedPolynomialToFlat =
      algebraMap N NF := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [nestedPolynomialToFlat, flatToNested_coefficient]
    · intro x
      simp [nestedPolynomialToFlat, flatPolynomialToNested]
  exact DFunLike.congr_fun he p

/-- Flattening the rational variables by embedding both independent families. -/
noncomputable def nestedToFlat : NF →+* RF :=
  IsFractionRing.lift (g := nestedPolynomialToFlat) (by
    intro p q h
    apply FaithfulSMul.algebraMap_injective N NF
    rw [← flatToNested_nestedPolynomial p, ← flatToNested_nestedPolynomial q, h])

/-- On nested polynomials, flattening is the flattening of the variables. -/
@[simp] theorem nestedToFlat_algebraMap (p : N) :
    nestedToFlat (algebraMap N NF p) = nestedPolynomialToFlat p :=
  IsFractionRing.lift_algebraMap _ _

/-- Nesting after flattening is the identity on the nested field. -/
@[simp] theorem flatToNested_nestedToFlat (x : NF) : flatToNested (nestedToFlat x) = x := by
  have h : (flatToNested (F := F) (σ := σ) (τ := τ)).comp nestedToFlat = RingHom.id NF := by
    apply IsFractionRing.ringHom_ext (A := N)
    intro p
    simp [flatToNested_nestedPolynomial]
  exact DFunLike.congr_fun h x

end Counting.GaussSeries
