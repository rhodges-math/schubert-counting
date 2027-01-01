module

public import SchubertCounting.Paper.CountingResidueTame
public import SchubertCounting.Paper.CountingResidueTorusPoints
public import SchubertCounting.Paper.CountingResidueSpecialK

/-! # Tame lifting in Laurent coordinates -/

@[expose] public section

namespace Counting

open IsLocalRing MonoidAlgebra MvPolynomial

variable {R G : Type*} [CommRing R] [IsLocalRing R] [CommGroup G]

/-- The special fiber of an `R`-algebra is an algebra over the residue field. -/
noncomputable local instance laurentSpecialFiberResidueAlgebra {B : Type*} [CommRing B]
    [Algebra R B] :
    Algebra (ResidueField R) (B ⧸ specialFiberIdeal R B) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

/-- Specialization of a Laurent equation algebra reduces every Laurent representative. -/
theorem laurentSystemSpecialEquiv_mk (f : List (MonoidAlgebra R G)) (x : MonoidAlgebra R G) :
    let B := MonoidAlgebra R G ⧸ Ideal.ofList f
    let J := specialFiberIdeal R B
    laurentSystemSpecialEquiv R G f (Ideal.Quotient.mk J (Ideal.Quotient.mk (Ideal.ofList f) x)) =
      Ideal.Quotient.mk (Ideal.ofList (f.map (laurentResidue R G))) (laurentResidue R G x) := by
  rfl

variable {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)
local notation "O" => v.valuationSubring
local notation "κ" => ResidueField O

/-- Tame reduction is an equivalence of the normalized equation points and acts
by the residue map on every torus coordinate. -/
theorem exists_tame_torus_coordinate_equiv {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (hA : (A.det : κ) ≠ 0)
    (E : Fin d → MvPolynomial (Fin d) O) (lo hi : Fin d → Fin d →₀ ℕ) (u : Fin d → κˣ)
    (hTerms : ∀ i, (E i).map (residue O) = monomial (lo i) 1 - monomial (hi i) (u i : κ))
    (hExp : ∀ i, ordinaryLaurentExponent (hi i) = ordinaryLaurentExponent (lo i) + A i) :
    let F := polynomialToLaurentTorus O (ι := Fin d)
    let I := Ideal.ofList (List.ofFn (F ∘ E))
    let B := MonoidAlgebra O (Multiplicative (Fin d → ℤ)) ⧸ I
    let Y := {x : {x : Fin d → κ // ∀ i, IsUnit (x i)} //
      ∀ i, aeval x.val ((E i).map (residue O)) = 0}
    ∃ e : (B →ₐ[O] O) ≃ Y,
      ∀ x i, (e x).val.val i = residue O (x (Ideal.Quotient.mk I (F (MvPolynomial.X i)))) := by
  intro F I B Y
  let _ : IsAlgClosed κ := valuation_residue_isAlgClosed v
  let G := Multiplicative (Fin d → ℤ)
  let P := MonoidAlgebra O G
  let f := F ∘ E
  let fs := List.ofFn f
  let J := specialFiberIdeal O B
  let Q := B ⧸ J
  let _ : Algebra κ Q := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let E₀ (i : Fin d) := (E i).map (residue O)
  let I₀ := Ideal.ofList (List.ofFn (polynomialToLaurentTorus κ ∘ E₀))
  let B₀ := MonoidAlgebra κ G ⧸ I₀
  let c (i : Fin d) := Multiplicative.ofAdd (ordinaryLaurentExponent (lo i))
  have hRed (i : Fin d) : laurentResidue O G (f i) =
      MonoidAlgebra.single (c i) 1 - MonoidAlgebra.single (c i * Multiplicative.ofAdd (A i))
        (u i : κ) := by
    change laurentResidue O G (polynomialToLaurentTorus O (E i)) = _
    rw [laurentResidue_polynomialToLaurentTorus, hTerms, map_sub, polynomialToLaurentTorus_monomial,
      polynomialToLaurentTorus_monomial, hExp]
    rfl
  have hI₀ : Ideal.ofList (fs.map (laurentResidue O G)) = I₀ := by
    change Ideal.ofList ((List.ofFn f).map (laurentResidue O G)) = _
    rw [List.map_ofFn]
    have hf : (laurentResidue O G) ∘ f = polynomialToLaurentTorus κ ∘ E₀ := by
      funext i
      exact laurentResidue_polynomialToLaurentTorus O (E i)
    change Ideal.ofList (List.ofFn ((laurentResidue O G) ∘ f)) = I₀
    rw [hf]
  let eB : Q ≃ₐ[κ] B₀ := (laurentSystemSpecialEquiv O G fs).trans
    (Ideal.quotientEquivAlgOfEq κ hI₀)
  have hB (x : P) : eB (Ideal.Quotient.mk J (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk I₀ (laurentResidue O G x) := by
    change Ideal.quotientEquivAlgOfEq κ hI₀
      (laurentSystemSpecialEquiv O G fs (Ideal.Quotient.mk J (Ideal.Quotient.mk I x))) = _
    rw [laurentSystemSpecialEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]
  let eHom : (Q →ₐ[κ] κ) ≃ (B₀ →ₐ[κ] κ) :=
    ⟨fun f => f.comp eB.symm.toAlgHom, fun f => f.comp eB.toAlgHom,
      fun f => AlgHom.ext fun q => congrArg f (eB.symm_apply_apply q),
      fun f => AlgHom.ext fun q => congrArg f (eB.apply_symm_apply q)⟩
  let eRes := laurentEquationPointsEquiv κ κ E₀
  let eRed := Equiv.ofBijective (integralPointResidueEval O (B := B))
    (torus_integral_reduction_bijective v A hA c u f hRed)
  let e := eRed.trans (eHom.trans eRes)
  refine ⟨e, fun x i => ?_⟩
  let Xi : P := polynomialToLaurentTorus O (MvPolynomial.X i)
  have hXi : laurentResidue O G Xi = polynomialToLaurentTorus κ (MvPolynomial.X i) := by
    change laurentResidue O (Multiplicative (Fin d → ℤ))
      (polynomialToLaurentTorus O (MvPolynomial.X i)) = _
    rw [laurentResidue_polynomialToLaurentTorus, MvPolynomial.map_X]
  change integralPointResidueEval O x
    (eB.symm (Ideal.Quotient.mk I₀ (polynomialToLaurentTorus κ (MvPolynomial.X i)))) = _
  rw [← hXi, ← hB, eB.symm_apply_apply, integralPointResidueEval_mk]

end Counting
