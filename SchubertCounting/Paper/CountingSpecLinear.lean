module

public import SchubertCounting.Paper.CountingGaussTransferTensor
public import SchubertCounting.Paper.CountingSpecDefs
public import SchubertCounting.Paper.CountingGaussTransferGaussSubstitution

/-! # Gauss valuations of linear forms in the anchor coordinates

The coordinates of `Ψ_𝒜` are linear forms `∑_a c_a t_a` in the anchor coordinates `t_a`, with
coefficients `c_a ∈ K(q)`. For the Gauss valuation on `K(q,t)` extending a valuation `v` on `K`,
with `ν(q) = W` and `ν(t_a) = T_a`:

* `inlFrac`: the inclusion `K(q) → K(q,t)`.
* `weightedGaussFrac_inlFrac`: the Gauss valuation on `K(q,t)` restricts to the one on `K(q)`.
* `weightedGaussFrac_linear`: since the `t_a` are distinct indeterminates,
  `ν(∑_a c_a t_a) = min_a {ν(c_a) + T_a}`.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Finset GaussSeries

noncomputable section

variable (K : Type*) [Field K] (σ A : Type*)

/-- The map `K[q] → K(q,t)` induced by `q ↦ q` is injective. -/
theorem inl_injective :
    Function.Injective ((algebraMap (MvPolynomial (σ ⊕ A) K)
      (FractionRing (MvPolynomial (σ ⊕ A) K))).comp
        (rename (R := K) (Sum.inl : σ → σ ⊕ A)).toRingHom) := by
  intro x y h
  exact rename_injective _ Sum.inl_injective ((IsFractionRing.injective
    (MvPolynomial (σ ⊕ A) K) (FractionRing (MvPolynomial (σ ⊕ A) K))) h)

/-- **The inclusion `K(q) → K(q,t)`** induced by `q ↦ q`. -/
def inlFrac : FractionRing (MvPolynomial σ K) →+* FractionRing (MvPolynomial (σ ⊕ A) K) :=
  IsFractionRing.lift (inl_injective K σ A)

variable {K σ A}

/-- On polynomials, the inclusion `K(q) → K(q,t)` is `q ↦ q`. -/
theorem inlFrac_algebraMap (f : MvPolynomial σ K) :
    inlFrac K σ A (algebraMap _ _ f) = algebraMap (MvPolynomial (σ ⊕ A) K)
      (FractionRing (MvPolynomial (σ ⊕ A) K)) (rename (Sum.inl : σ → σ ⊕ A) f) :=
  IsFractionRing.lift_algebraMap (inl_injective K σ A) f

/-- The inclusion `K(q) → K(q,t)` is injective. -/
theorem inlFrac_injective : Function.Injective (inlFrac K σ A) :=
  (inlFrac K σ A).injective

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : AddValuation K (WithTop Γ)) (W : σ → Γ) (T : A → Γ)

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private theorem gaussCosts_mapDomain_inl (m : σ →₀ ℕ) :
    gaussCosts (Sum.elim W T) (m.mapDomain Sum.inl) = gaussCosts W m := by
  classical
  have h : (gaussCosts (Sum.elim W T)).comp (Finsupp.mapDomain.addMonoidHom Sum.inl) =
      gaussCosts W := by
    apply Finsupp.addHom_ext
    intro i k
    simp [Finsupp.mapDomain_single, gaussCosts_single]
  exact congrArg (fun f : (σ →₀ ℕ) →+ Γ => f m) h

/-- Renaming `q ↦ q` into `K[q,t]` preserves the Gauss valuation of a polynomial. -/
theorem weightedGauss_rename_inl (P : MvPolynomial σ K) :
    weightedGauss v (gaussCosts (Sum.elim W T)) (rename Sum.inl P) =
      weightedGauss v (gaussCosts W) P := by
  classical
  rw [weightedGauss, support_rename_of_injective Sum.inl_injective, Finset.inf_image]
  refine Finset.inf_congr rfl fun m _ => ?_
  rw [Function.comp_apply, weightedTerm, weightedTerm, coeff_rename_mapDomain _ Sum.inl_injective,
    gaussCosts_mapDomain_inl]

variable [Fintype σ] [Fintype A]

/-- **The Gauss valuation on `K(q,t)` restricts to the one on `K(q)`.** -/
theorem weightedGaussFrac_inlFrac (x : FractionRing (MvPolynomial σ K)) :
    weightedGaussFrac v (gaussCosts (Sum.elim W T)) (inlFrac K σ A x) =
      weightedGaussFrac v (gaussCosts W) x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) x
  rw [map_div₀, inlFrac_algebraMap, inlFrac_algebraMap, AddValuation.map_div,
    AddValuation.map_div, weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap,
    weightedGaussFrac_algebraMap, weightedGaussFrac_algebraMap, weightedGauss_rename_inl,
    weightedGauss_rename_inl]

/-- The anchor coordinate `t_a ∈ K(q,t)`. -/
abbrev anchorVar (a : A) : FractionRing (MvPolynomial (σ ⊕ A) K) :=
  algebraMap (MvPolynomial (σ ⊕ A) K) _ (X (Sum.inr a))

/-- `ν(t_a) = T_a`. -/
theorem weightedGaussFrac_anchorVar (a : A) :
    weightedGaussFrac v (gaussCosts (Sum.elim W T)) (anchorVar (K := K) (σ := σ) a) = ↑(T a) := by
  rw [anchorVar, weightedGaussFrac_algebraMap, ← weightedGaussVal_apply, weightedGaussVal_X]
  rfl

/-- **The Gauss valuation of a linear form in the anchor coordinates**:
`ν(∑_a c_a t_a) = min_a {ν(c_a) + T_a}`. -/
theorem weightedGaussFrac_linear (c : A → FractionRing (MvPolynomial σ K)) :
    weightedGaussFrac v (gaussCosts (Sum.elim W T))
        (∑ a, inlFrac K σ A (c a) * anchorVar a) =
      univ.inf fun a => weightedGaussFrac v (gaussCosts W) (c a) + ↑(T a) := by
  classical
  let ν := weightedGaussFrac v (gaussCosts (Sum.elim W T))
  have hterm (a : A) : ν (inlFrac K σ A (c a) * anchorVar a) =
      weightedGaussFrac v (gaussCosts W) (c a) + ↑(T a) := by
    rw [AddValuation.map_mul, weightedGaussFrac_inlFrac, weightedGaussFrac_anchorVar]
  simp only [← hterm]
  apply le_antisymm
  · obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (M := nonZeroDivisors
      (MvPolynomial σ K)) (S := FractionRing (MvPolynomial σ K)) univ c
    choose f hf using fun a => hd a (mem_univ a)
    have hd0 : (d : MvPolynomial σ K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hd0' : algebraMap _ (FractionRing (MvPolynomial σ K)) (d : MvPolynomial σ K) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd0
    have hc (a : A) : inlFrac K σ A (c a) * anchorVar a =
        (algebraMap (MvPolynomial (σ ⊕ A) K) _ (rename (Sum.inl : σ → σ ⊕ A) (f a)) /
          algebraMap (MvPolynomial (σ ⊕ A) K) _
            (rename (Sum.inl : σ → σ ⊕ A) (d : MvPolynomial σ K))) * anchorVar a := by
      have h := hf a
      rw [Algebra.smul_def] at h
      have hca : c a = algebraMap _ _ (f a) /
          algebraMap _ (FractionRing (MvPolynomial σ K)) (d : MvPolynomial σ K) := by
        rw [eq_div_iff hd0', mul_comm, h]
      rw [hca, map_div₀, inlFrac_algebraMap, inlFrac_algebraMap]
    simp only [hc]
    exact Finset.le_inf fun a _ =>
      weightedGaussFrac_anchored_sum_le_term v _ f (rename Sum.inl (d : MvPolynomial σ K)) a
  · exact AddValuation.map_le_sum _ fun a _ => Finset.inf_le (mem_univ a)

end

end Counting.Spec
