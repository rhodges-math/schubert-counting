module

public import SchubertCounting.Paper.CountingResidueCount
public import SchubertCounting.Paper.CountingResidueTorusUnits

/-! # Specialization to a full-rank Laurent binomial system -/

@[expose] public section

namespace Counting

open IsLocalRing MonoidAlgebra RingTheory.Sequence TensorProduct

variable (R G : Type*) [CommRing R] [IsLocalRing R] [CommGroup G]

/-- Quotienting by Laurent equations and taking the special fiber gives the Laurent
algebra modulo the coefficientwise reductions of the equations. -/
noncomputable def laurentSystemSpecialEquiv (f : List (MonoidAlgebra R G)) :
    let B := MonoidAlgebra R G ⧸ Ideal.ofList f
    let J := specialFiberIdeal R B
    let _ : Algebra (ResidueField R) (B ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    (B ⧸ J) ≃ₐ[ResidueField R]
      (MonoidAlgebra (ResidueField R) G ⧸ Ideal.ofList (f.map (laurentResidue R G))) := by
  let A := MonoidAlgebra R G
  let I := Ideal.ofList f
  let J := specialFiberIdeal R A
  let B := A ⧸ I
  let κ := ResidueField R
  let N := specialFiberIdeal R B
  let _ : Algebra κ (B ⧸ N) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hN : N = J.map (Ideal.Quotient.mk I) := by
    change (maximalIdeal R).map (algebraMap R B) =
      ((maximalIdeal R).map (algebraMap R A)).map (Ideal.Quotient.mk I)
    rw [Ideal.map_map]
    rfl
  let e₀ := Ideal.quotientEquivAlgOfEq R hN
  let e₁ := DoubleQuot.quotQuotEquivCommₐ R I J
  let e := laurentSpecialFiberEquiv R G
  have he : Ideal.ofList (f.map (laurentResidue R G)) =
      (I.map (Ideal.Quotient.mk J)).map e.toRingHom := by
    change Ideal.ofList _ = ((Ideal.ofList f).map (Ideal.Quotient.mk J)).map e.toRingHom
    rw [Ideal.map_ofList, Ideal.map_ofList, List.map_map]
    rfl
  let e₂ := Ideal.quotientEquivAlg (I.map (Ideal.Quotient.mk J))
    (Ideal.ofList (f.map (laurentResidue R G))) e he
  let _ : IsScalarTower R κ (B ⧸ N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (e₀.trans (e₁.trans e₂)).extendScalarsOfSurjective residue_surjective

variable {d : ℕ}

/-- A Laurent system with binomial reductions has a regular residual sequence and
its special fiber is the corresponding binomial algebra. -/
theorem laurent_system_binomial_specialization [IsAlgClosed (ResidueField R)]
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (c : Fin d → Multiplicative (Fin d → ℤ)) (u : Fin d → (ResidueField R)ˣ)
    (f : Fin d → MonoidAlgebra R (Multiplicative (Fin d → ℤ)))
    (hTerms : ∀ i, laurentResidue R (Multiplicative (Fin d → ℤ)) (f i) =
      single (c i) 1 - single (c i * Multiplicative.ofAdd (A i)) (u i : ResidueField R)) :
    let P := MonoidAlgebra R (Multiplicative (Fin d → ℤ))
    let B := P ⧸ Ideal.ofList (List.ofFn f)
    let J := specialFiberIdeal R B
    let _ : Algebra (ResidueField R) (B ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    IsWeaklyRegular (P ⧸ specialFiberIdeal R P)
      ((List.ofFn f).map (Ideal.Quotient.mk (specialFiberIdeal R P))) ∧
      Nonempty ((B ⧸ J) ≃ₐ[ResidueField R] TorusBinomialAlgebra A (fun i => (u i)⁻¹)) := by
  let G := Multiplicative (Fin d → ℤ)
  let P := MonoidAlgebra R G
  let J := specialFiberIdeal R P
  let fs := List.ofFn f
  let B := P ⧸ Ideal.ofList fs
  let B₀ := B ⧸ specialFiberIdeal R B
  let _ : Algebra (ResidueField R) B₀ := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hFs : fs.map (laurentResidue R G) = List.ofFn
      (fun i => single (c i) 1 - single (c i * Multiplicative.ofAdd (A i))
        (u i : ResidueField R)) := by
    simp only [fs, List.map_ofFn]
    exact congrArg List.ofFn (funext hTerms)
  have hReg : IsWeaklyRegular (P ⧸ J) (fs.map (Ideal.Quotient.mk J)) := by
    let e := (laurentSpecialFiberEquiv R G).toRingEquiv
    apply (isWeaklyRegular_ringEquiv_iff e _).mpr
    have hMap : (fs.map (Ideal.Quotient.mk J)).map e = fs.map (laurentResidue R G) := by
      rw [List.map_map]
      rfl
    rw [hMap, hFs]
    exact torus_binomial_unit_scaled_regular A hA c u
  have hIdeal : Ideal.ofList (fs.map (laurentResidue R G)) =
      monomialBinomialIdeal (fun i => Multiplicative.ofAdd (A i)) (fun i => (u i)⁻¹) := by
    rw [hFs]
    exact torus_binomial_unit_scaled_ideal A c u
  let e : B₀ ≃ₐ[ResidueField R] TorusBinomialAlgebra A (fun i => (u i)⁻¹) :=
    (laurentSystemSpecialEquiv R G fs).trans (Ideal.quotientEquivAlgOfEq (ResidueField R) hIdeal)
  exact ⟨hReg, ⟨e⟩⟩

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O

variable {d : ℕ}

/-- A square Laurent system reducing to full-rank binomials has exactly determinant
weight many integral points when the generic local algebras are reduced. -/
theorem torus_integral_points_card_of_binomial [IsAlgClosed (ResidueField v.valuationSubring)]
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (c : Fin d → Multiplicative (Fin d → ℤ)) (u : Fin d → κˣ)
    (f : Fin d → MonoidAlgebra O (Multiplicative (Fin d → ℤ)))
    (hTerms : ∀ i, laurentResidue O (Multiplicative (Fin d → ℤ)) (f i) =
      single (c i) 1 - single (c i * Multiplicative.ofAdd (A i)) (u i : κ))
    (hRed :
      let B := MonoidAlgebra O (Multiplicative (Fin d → ℤ)) ⧸ Ideal.ofList (List.ofFn f)
      let J : Ideal B := specialFiberIdeal O B
      let _ : Algebra κ (B ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      Module.Finite κ (B ⧸ J) → ∀ q : PrimeSpectrum (B ⧸ J),
        let p : Ideal B := q.asIdeal.comap (Ideal.Quotient.mk J)
        IsReduced (K ⊗[O] @Localization.AtPrime B _ p _)) :
    Nat.card ((MonoidAlgebra O (Multiplicative (Fin d → ℤ)) ⧸ Ideal.ofList (List.ofFn f))
      →ₐ[O] O) = A.det.natAbs := by
  let G := Multiplicative (Fin d → ℤ)
  let L := MonoidAlgebra O G
  let fs := List.ofFn f
  let B := L ⧸ Ideal.ofList fs
  let B₀ := B ⧸ specialFiberIdeal O B
  let _ : Algebra κ B₀ := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let _ : Algebra.FinitePresentation O L := multiplicativeLaurent_finitePresentation O
  let _ : Module.Free O L := Module.Free.of_basis (MonoidAlgebra.basis G O)
  obtain ⟨hReg, ⟨e⟩⟩ := laurent_system_binomial_specialization O A hA c u f hTerms
  obtain ⟨hFin, hLength⟩ := torus_binomial_length A hA (fun i => (u i)⁻¹)
  let _ := hFin
  have hBfin : Module.Finite κ B₀ := Module.Finite.of_surjective
    e.symm.toLinearMap e.symm.surjective
  exact (regular_residue_card v fs hReg (hRed hBfin) hBfin).trans
    (e.toLinearEquiv.finrank_eq.trans hLength)

end Counting
