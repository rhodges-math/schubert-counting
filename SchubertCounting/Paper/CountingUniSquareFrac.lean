module

public import SchubertCounting.Paper.CountingUniSquareCentral
public import SchubertCounting.Paper.CountingUniversalTupleFractionMaps

/-! # Rational functions over a division algebra (the `𝔅(π)` clause of Proposition 7.40)

Let `𝔅` be a division ring and `𝔅(ν) = Frac 𝔅 ν` its ring of rational functions in central
variables `ν`.

* `ofPoly_cpoly_commute`: polynomials with central coefficients are central in `𝔅(ν)`;
* `exists_central_clear`: if `𝔅` is finite-dimensional over a central subfield `C`, every element
  of `𝔅(ν)` is a fraction with denominator in `C[ν]` (Lemma 5.28);
* `frac_center_finiteDimensional`: `𝔅(ν)` is finite-dimensional over its center when `𝔅` is;
* `frac_basis_bijective`: if `E₂ = ⊕_j u_j 𝔅` for central `u_j` (the identification of
  Lemma 7.35), then `E₂(ν) = ⊕_j u_j 𝔅(ν)`; localization commutes with extension of scalars.
-/

@[expose] public section

namespace Counting.UniSquare

open CentralMultivar Module

noncomputable section

variable {E : Type*} [DivisionRing E] {C : Type*} [Field C] [Algebra C E] {ν : Type*}

/-- Polynomials with central coefficients commute with all polynomials. -/
theorem cpoly_commute (f : MvPolynomial ν C) (p : Polys E ν) : Commute (cpoly f) p := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact hf.add_left hg
  | single m c =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => exact hp.add_right hq
    | single n e =>
      rw [cpoly_single]
      change AddMonoidAlgebra.single m (algebraMap C E c) * AddMonoidAlgebra.single n e =
        AddMonoidAlgebra.single n e * AddMonoidAlgebra.single m (algebraMap C E c)
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_comm,
        Algebra.commutes]

variable [Fintype ν]

/-- Polynomials with central coefficients are central in `𝔅(ν)`. -/
theorem ofPoly_cpoly_commute (f : MvPolynomial ν C) (y : Frac E ν) :
    Commute (ofPoly (cpoly f : Polys E ν)) y := by
  obtain ⟨p, q, hq, hy⟩ := exists_clear_left y
  have hne : (ofPoly q : Frac E ν) ≠ 0 := (map_ne_zero_iff _ ofPoly_injective).mpr hq
  have he : (ofPoly q)⁻¹ * ofPoly p = y := by
    rw [← hy, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hp (p : Polys E ν) : Commute (ofPoly (cpoly f : Polys E ν)) (ofPoly p) :=
    (cpoly_commute f p).map ofPoly
  rw [← he]
  exact (hp q).inv_right₀.mul_right (hp p)

/-- A nonzero central polynomial is nonzero in `𝔅(ν)`. -/
theorem ofPoly_cpoly_ne_zero {f : MvPolynomial ν C} (hf : f ≠ 0) :
    (ofPoly (cpoly f : Polys E ν) : Frac E ν) ≠ 0 :=
  (map_ne_zero_iff _ ofPoly_injective).mpr
    ((map_ne_zero_iff _ (AddMonoidAlgebra.map_injective (algebraMap C E).toAddMonoidHom
      (algebraMap C E).injective)).mpr hf)

/-- **Lemma 5.28** (central denominators). If `𝔅` has a basis over the central subfield `C`, every
`y ∈ 𝔅(ν)` satisfies `f y = P` for a nonzero `f ∈ C[ν]` and a polynomial `P`. -/
theorem exists_central_clear {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι C E)
    (y : Frac E ν) :
    ∃ (f : MvPolynomial ν C) (P : Polys E ν), f ≠ 0 ∧ ofPoly (cpoly f) * y = ofPoly P := by
  obtain ⟨p, q, hq, hy⟩ := exists_clear_left y
  obtain ⟨Q, f, hf, hQ⟩ := exists_central_multiple b hq
  refine ⟨f, Q * p, hf, ?_⟩
  have hne : (ofPoly q : Frac E ν) ≠ 0 := (map_ne_zero_iff _ ofPoly_injective).mpr hq
  have hc : ofPoly q * ofPoly Q = (ofPoly (cpoly f) : Frac E ν) := by rw [← map_mul, hQ]
  have hc' : ofPoly Q * ofPoly q = (ofPoly (cpoly f) : Frac E ν) := by
    have h1 : (ofPoly Q : Frac E ν) = (ofPoly q)⁻¹ * ofPoly (cpoly f) := by
      rw [← hc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [h1, mul_assoc, (ofPoly_cpoly_commute f _).eq, ← mul_assoc, inv_mul_cancel₀ hne,
      one_mul]
  rw [← hc', mul_assoc, hy, map_mul]

omit [Algebra C E] in
/-- **Lemma 5.28** (finiteness). If `𝔅` is finite-dimensional over its center, so is `𝔅(ν)`. -/
theorem frac_center_finiteDimensional [FiniteDimensional (Subring.center E) E] :
    FiniteDimensional (Subring.center (Frac E ν)) (Frac E ν) := by
  classical
  let b := Module.finBasis (Subring.center E) E
  refine ⟨⟨Finset.univ.image (fun j => foldedFractionConst (ι := ν) (b j)), ?_⟩⟩
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨f, P, hf, hP⟩ := exists_central_clear b y
  have hc0 := ofPoly_cpoly_ne_zero (E := E) (ν := ν) hf
  have hy : y = (ofPoly (cpoly f))⁻¹ * ofPoly P := by
    rw [← hP, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  rw [hy, ← sum_coordPoly b P, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hz : (ofPoly (cpoly f))⁻¹ * ofPoly (cpoly (coordPoly b j P)) ∈
      Subring.center (Frac E ν) := by
    refine Subring.mem_center_iff.mpr fun g => ?_
    exact (((ofPoly_cpoly_commute f g).inv_left₀).mul_left
      (ofPoly_cpoly_commute (coordPoly b j P) g)).eq.symm
  have he : (ofPoly (cpoly f))⁻¹ *
      ofPoly (AddMonoidAlgebra.single 0 (b j) * cpoly (coordPoly b j P)) =
      (⟨_, hz⟩ : Subring.center (Frac E ν)) • foldedFractionConst (b j) := by
    change _ = ((ofPoly (cpoly f))⁻¹ * ofPoly (cpoly (coordPoly b j P))) *
      ofPoly (AddMonoidAlgebra.single 0 (b j))
    rw [map_mul, ← (ofPoly_cpoly_commute _ _).eq, mul_assoc]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end

end Counting.UniSquare
