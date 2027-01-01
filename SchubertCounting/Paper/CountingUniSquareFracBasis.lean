module

public import SchubertCounting.Paper.CountingUniSquareFrac
public import SchubertCounting.Paper.CountingUniversalTupleCyclicFractionAlgebra

/-! # Localization commutes with extension of scalars

Let `e : 𝔅 → E₂` be a ring map and `u_1, …, u_d` central elements of `E₂` with
`E₂ = ⊕_j u_j e(𝔅)` (the identification of Lemma 7.35). If `𝔅` is finite-dimensional over its
center, then `E₂(ν) = ⊕_j u_j e(𝔅(ν))` (`frac_basis_bijective`). The center of `𝔅` acts centrally
on `E₂`, `E₂` is finite-dimensional over it, and every element of `E₂(ν)` is a fraction with
denominator in `Cent(𝔅)[ν]` (Lemma 5.28), which is the proof in Proposition 7.40.
-/

@[expose] public section

namespace Counting.UniSquare

open CentralMultivar Module

noncomputable section

variable {E E₂ : Type*} [DivisionRing E] [DivisionRing E₂] {d : ℕ} (u : Fin d → E₂)
  (e : E →+* E₂)

/-- The map `v ↦ ∑_j u_j e(v_j)`. -/
def basisSum : (Fin d → E) →+ E₂ where
  toFun v := ∑ j, u j * e (v j)
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

variable {u e}

/-- With central `u_j` and `E₂ = ⊕_j u_j e(𝔅)`, the image of the center of `𝔅` is central. -/
theorem center_image_commute (hu : ∀ (j : Fin d) (x : E₂), Commute (u j) x)
    (hb : Function.Surjective (basisSum u e)) {c : E} (hc : c ∈ Subring.center E) (x : E₂) :
    Commute (e c) x := by
  obtain ⟨v, rfl⟩ := hb x
  change Commute (e c) (∑ j, u j * e (v j))
  refine Commute.sum_right _ _ _ fun j _ => ?_
  refine ((hu j (e c)).symm).mul_right ?_
  exact (show Commute c (v j) from (Subring.mem_center_iff.mp hc (v j)).symm).map e

/-- The center of `𝔅` acting on `E₂` through `e`. -/
@[instance_reducible] def centerAlgebra (hu : ∀ (j : Fin d) (x : E₂), Commute (u j) x)
    (hb : Function.Surjective (basisSum u e)) : Algebra (Subring.center E) E₂ :=
  (e.comp (Subring.center E).subtype).toAlgebra' fun c x =>
    (center_image_commute hu hb c.2 x).eq

/-- `E₂` is finite-dimensional over the center of `𝔅`. -/
theorem center_finiteDimensional [FiniteDimensional (Subring.center E) E]
    (hu : ∀ (j : Fin d) (x : E₂), Commute (u j) x) (hb : Function.Surjective (basisSum u e)) :
    letI := centerAlgebra hu hb
    FiniteDimensional (Subring.center E) E₂ := by
  classical
  let _ := centerAlgebra hu hb
  let β := Module.finBasis (Subring.center E) E
  refine ⟨⟨Finset.univ.image
    (fun p : Fin d × Fin (finrank (Subring.center E) E) => u p.1 * e (β p.2)), ?_⟩⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨v, rfl⟩ := hb x
  change ∑ j, u j * e (v j) ∈ _
  refine Submodule.sum_mem _ fun j _ => ?_
  have hv : v j = ∑ i, (β.repr (v j) i : E) * β i := by
    conv_lhs => rw [← β.sum_repr (v j)]
    rfl
  change u j * e (v j) ∈ _
  rw [hv, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have he : u j * e ((β.repr (v j) i : E) * β i) = β.repr (v j) i • (u j * e (β i)) := by
    rw [Algebra.smul_def, map_mul]
    change _ = e (β.repr (v j) i : E) * (u j * e (β i))
    rw [← mul_assoc, ← mul_assoc, (hu j _).eq]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)))

variable {ν : Type*}

/-- Every polynomial over `E₂` is `∑_j u_j e(V_j)` for polynomials `V_j` over `𝔅`. -/
theorem exists_poly_decomp (hb : Function.Surjective (basisSum u e)) (P : Polys E₂ ν) :
    ∃ V : Fin d → Polys E ν, P = ∑ j : Fin d, AddMonoidAlgebra.single 0 (u j) *
      AddMonoidAlgebra.mapRingHom (ν →₀ ℕ) e (V j) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨V, rfl⟩ := hP
    obtain ⟨W, rfl⟩ := hQ
    exact ⟨V + W, by simp [mul_add, Finset.sum_add_distrib]⟩
  | single m x =>
    obtain ⟨v, rfl⟩ := hb x
    refine ⟨fun j => AddMonoidAlgebra.single m (v j), ?_⟩
    change AddMonoidAlgebra.single m (∑ j, u j * e (v j)) = _
    simp only [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.single_mul_single, zero_add]
    exact map_sum (AddMonoidAlgebra.singleAddHom (R := E₂) m) (fun j => u j * e (v j))
      Finset.univ

/-- A polynomial combination `∑_j u_j e(W_j)` vanishes only if all `W_j` vanish. -/
theorem poly_decomp_eq_zero (hb : Function.Injective (basisSum u e)) (W : Fin d → Polys E ν)
    (h : ∑ j : Fin d, AddMonoidAlgebra.single 0 (u j) *
      AddMonoidAlgebra.mapRingHom (ν →₀ ℕ) e (W j) = 0) (j : Fin d) : W j = 0 := by
  have hc (m : ν →₀ ℕ) : (fun j => (W j).coeff m) = 0 := by
    apply hb
    rw [map_zero]
    have := congrArg (fun P : Polys E₂ ν => P.coeff m) h
    simpa [basisSum, AddMonoidAlgebra.coeff_single_zero_mul,
      AddMonoidAlgebra.coeff_mapRingHom] using this
  apply AddMonoidAlgebra.ext
  ext m
  exact congrFun (hc m) j

variable [Fintype ν]

/-- **Proposition 7.40** (`𝔅(π) ⊗_K K₁ = 𝔅_{K₁}(π)`). If `𝔅` is finite-dimensional over its
center, the `u_j` are central and `E₂ = ⊕_j u_j e(𝔅)`, then `E₂(ν) = ⊕_j u_j e(𝔅(ν))`. -/
theorem frac_basis_bijective [FiniteDimensional (Subring.center E) E]
    (hu : ∀ (j : Fin d) (x : E₂), Commute (u j) x) (hb : Function.Bijective (basisSum u e)) :
    Function.Bijective
      (basisSum (fun j => foldedFractionConst (ι := ν) (u j)) (mapCoeffs e)) := by
  classical
  have hcu (j : Fin d) (y : Frac E₂ ν) : Commute (foldedFractionConst (u j)) y :=
    foldedFraction_const_commutes (u j) (hu j) y
  refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv => ?_, fun y => ?_⟩
  · let b := Module.finBasis (Subring.center E) E
    have hcl (j : Fin d) := exists_central_clear (ν := ν) b (v j)
    choose f P hf hP using hcl
    let F := ∏ j, f j
    have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hf j
    let W : Fin d → Polys E ν := fun j => cpoly (∏ i ∈ Finset.univ.erase j, f i) * P j
    have hW (j : Fin d) : ofPoly (cpoly F) * v j = ofPoly (W j) := by
      have hFj : F = (∏ i ∈ Finset.univ.erase j, f i) * f j :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
      rw [hFj, map_mul, map_mul, mul_assoc, hP j, ← map_mul]
    let c₂ := mapCoeffs e (ofPoly (cpoly F : Polys E ν))
    have h0 : (ofPoly (∑ j, AddMonoidAlgebra.single 0 (u j) *
        AddMonoidAlgebra.mapRingHom (ν →₀ ℕ) e (W j)) : Frac E₂ ν) = ofPoly 0 := by
      calc (ofPoly (∑ j, AddMonoidAlgebra.single 0 (u j) *
            AddMonoidAlgebra.mapRingHom (ν →₀ ℕ) e (W j)) : Frac E₂ ν)
          = ∑ j, foldedFractionConst (u j) * mapCoeffs e (ofPoly (W j)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, mapCoeffs_ofPoly]
            rfl
        _ = c₂ * ∑ j, foldedFractionConst (u j) * mapCoeffs e (v j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hW, map_mul, ← mul_assoc, ← mul_assoc, (hcu j c₂).eq]
        _ = ofPoly 0 := by
            change c₂ * basisSum (fun j => foldedFractionConst (ι := ν) (u j)) (mapCoeffs e) v = _
            rw [hv, mul_zero, map_zero]
    funext j
    have hWj := poly_decomp_eq_zero hb.1 W (ofPoly_injective h0) j
    have h := hW j
    rw [hWj, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (ofPoly_cpoly_ne_zero hF)
  · let _ := centerAlgebra hu hb.2
    have _ := center_finiteDimensional hu hb.2
    let b₂ := Module.finBasis (Subring.center E) E₂
    have hmap (f : MvPolynomial ν (Subring.center E)) : (cpoly f : Polys E₂ ν) =
        AddMonoidAlgebra.mapRingHom (ν →₀ ℕ) e (cpoly f : Polys E ν) := by
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | single m c =>
        rw [cpoly_single, cpoly_single, AddMonoidAlgebra.mapRingHom_single]
        rfl
    obtain ⟨f, P₂, hf, hP⟩ := exists_central_clear b₂ y
    obtain ⟨V, hV⟩ := exists_poly_decomp hb.2 P₂
    have hc0 : (ofPoly (cpoly f : Polys E₂ ν) : Frac E₂ ν) ≠ 0 := ofPoly_cpoly_ne_zero hf
    refine ⟨fun j => (ofPoly (cpoly f : Polys E ν))⁻¹ * ofPoly (V j), ?_⟩
    change ∑ j, foldedFractionConst (u j) *
      mapCoeffs e ((ofPoly (cpoly f : Polys E ν))⁻¹ * ofPoly (V j)) = y
    have hy : y = (ofPoly (cpoly f : Polys E₂ ν))⁻¹ * ofPoly P₂ := by
      rw [← hP, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [hy, hV, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_inv₀, mapCoeffs_ofPoly]
    rw [← hmap f]
    change foldedFractionConst (u j) * _ = _ * (foldedFractionConst (u j) * _)
    rw [← mul_assoc, ← mul_assoc, (hcu j _).eq]

end

end Counting.UniSquare
