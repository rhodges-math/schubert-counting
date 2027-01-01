module

public import SchubertCounting.Paper.CountingResidueSimple
public import SchubertCounting.Paper.CountingResidueTorusCount

/-! # Tame reduction of Laurent equations -/

@[expose] public section

namespace Counting

open IsLocalRing MonoidAlgebra RingTheory.Sequence

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable {B : Type*} [CommRing B] [Algebra R B]

/-- The special fiber is an algebra over the residue field. -/
noncomputable local instance specialFiberResidueAlgebra :
    Algebra (ResidueField R) (B ⧸ specialFiberIdeal R B) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

/-- Coefficientwise reduction of an integral point, viewed as a residue-field point
of the special fiber. -/
noncomputable def integralPointResidueEval (f : B →ₐ[R] R) :
    (B ⧸ specialFiberIdeal R B) →ₐ[ResidueField R] ResidueField R := by
  let J := specialFiberIdeal R B
  let κ := ResidueField R
  let _ : Algebra κ (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : IsScalarTower R κ (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := (Algebra.ofId R κ).comp f
  have hg : J ≤ RingHom.ker g.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change residue R (f (algebraMap R B r)) = 0
    rw [f.commutes, Algebra.algebraMap_self, RingHom.id_apply, residue_eq_zero_iff]
    exact hr
  let h : (B ⧸ J) →ₐ[R] κ := Ideal.Quotient.liftₐ J g hg
  exact AlgHom.extendScalarsOfSurjective (R := R) (S := κ) (residue_surjective (R := R)) h

/-- Evaluating the reduction is reducing the evaluated integral coordinate. -/
theorem integralPointResidueEval_mk (f : B →ₐ[R] R) (x : B) :
    integralPointResidueEval R f (Ideal.Quotient.mk (specialFiberIdeal R B) x) =
      residue R (f x) := rfl

/-- The residue point of an integral point has its reduction prime as kernel. -/
theorem integralPointResidueEval_kernel (f : B →ₐ[R] R) :
    RingHom.ker (integralPointResidueEval R f).toRingHom =
      (integralPointReduction R f).asIdeal := by
  let φ := Ideal.Quotient.mk (specialFiberIdeal R B)
  exact (Ideal.map_comap_of_surjective φ Ideal.Quotient.mk_surjective
    (RingHom.ker (integralPointResidueEval R f).toRingHom)).symm

/-- Passing from a prime to its residue-field point preserves bijectivity. -/
theorem integralPointResidueEval_bijective [IsAlgClosed (ResidueField R)]
    [Module.Finite (ResidueField R) (B ⧸ specialFiberIdeal R B)]
    (h : Function.Bijective (integralPointReduction R (B := B))) :
    Function.Bijective (integralPointResidueEval R (B := B)) := by
  let Q := B ⧸ specialFiberIdeal R B
  let e := finiteAlgebraPointEquivPrime (ResidueField R) Q
  have he : integralPointResidueEval R (B := B) = e.symm ∘ integralPointReduction R (B := B) := by
    funext f
    apply e.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact PrimeSpectrum.ext (integralPointResidueEval_kernel R (B := B) f)
  rw [he]
  exact e.symm.bijective.comp h

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O

/-- If the determinant is nonzero in the residue field, the reduction map on points
of the Laurent system is bijective. -/
theorem torus_integral_reduction_bijective [IsAlgClosed (ResidueField v.valuationSubring)]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : (A.det : κ) ≠ 0)
    (c : Fin d → Multiplicative (Fin d → ℤ)) (u : Fin d → κˣ)
    (f : Fin d → MonoidAlgebra O (Multiplicative (Fin d → ℤ)))
    (hTerms : ∀ i, laurentResidue O (Multiplicative (Fin d → ℤ)) (f i) =
      single (c i) 1 - single (c i * Multiplicative.ofAdd (A i)) (u i : κ)) :
    Function.Bijective (integralPointResidueEval O
      (B := MonoidAlgebra O (Multiplicative (Fin d → ℤ)) ⧸ Ideal.ofList (List.ofFn f))) := by
  let G := Multiplicative (Fin d → ℤ)
  let P := MonoidAlgebra O G
  let fs := List.ofFn f
  let B := P ⧸ Ideal.ofList fs
  let Q := B ⧸ specialFiberIdeal O B
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : Algebra.FinitePresentation O P := multiplicativeLaurent_finitePresentation O
  let _ : Module.Free O P := Module.Free.of_basis (MonoidAlgebra.basis G O)
  have hn : A.det ≠ 0 := fun h => hA (by rw [h, Int.cast_zero])
  obtain ⟨hReg, ⟨e⟩⟩ := laurent_system_binomial_specialization O A hn c u f hTerms
  let _ := (torus_binomial_length A hn (fun i => (u i)⁻¹)).1
  have hFin : Module.Finite κ Q := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let _ := hFin
  let _ := torus_binomial_reduced A hA (fun i => (u i)⁻¹)
  have hRed : IsReduced Q := isReduced_of_injective e e.injective
  have h := regular_residue_reduction_bijective v fs hReg hFin hRed
  exact integralPointResidueEval_bijective O (B := B) h

end Counting
