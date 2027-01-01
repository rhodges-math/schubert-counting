module

public import SchubertCounting.Paper.CountingSpecGauss
public import SchubertCounting.Paper.CountingSpecPiecewise

/-! # Coefficient specialization

Lemma 5.13 and (5.12). `𝕀` is a domain with fraction field `K = K_gen`, `φ : 𝕀 → K_sp`,
`ord` a valuation on `K` with `ord(c) = 0` if `c̄ ≠ 0` and `ord(c) > 0` if `c̄ = 0`, and
`ν_τ = specGauss ord γ τ` the Gauss valuation on `K(q)` with `ν_τ(c) = τ ord(c)`, `ν_τ(q) = γ`.

* `piecewiseAffineOn_inf'`, `PiecewiseAffineOn.sub`: minima and differences.
* `matrix_specialization`: **(5.12)**.
* `coefficient_specialization`: **Lemma 5.13** (i) and (ii).
-/

@[expose] public section

namespace Counting.Spec

open Set Finset MvPolynomial GaussSeries Filter

noncomputable section

section Piecewise

private theorem ordConnected_affine_le (α β : ℝ) : {τ : ℝ | α * τ ≤ β}.OrdConnected := by
  refine ⟨fun x hx y hy t ht => ?_⟩
  change α * t ≤ β
  change α * x ≤ β at hx
  change α * y ≤ β at hy
  rcases le_total 0 α with h | h
  · nlinarith [ht.2]
  · nlinarith [ht.1]

/-- A minimum of finitely many affine functions is continuous and piecewise affine with finitely
many pieces on every interval. -/
theorem piecewiseAffineOn_inf' {κ : Type*} {I : Set ℝ} (hI : I.OrdConnected) (S : Finset κ)
    (hS : S.Nonempty) (s c : κ → ℝ) :
    PiecewiseAffineOn I fun τ => S.inf' hS fun k => s k * τ + c k := by
  classical
  let e := S.equivFin
  let J (j : Fin S.card) : Set ℝ :=
    I ∩ ⋂ k ∈ S, {τ | (s (e.symm j) - s k) * τ ≤ c k - c (e.symm j)}
  refine ⟨ContinuousOn.finset_inf'_apply hS fun k _ =>
      ((continuous_id.const_mul (s k)).add_const (c k)).continuousOn,
    S.card, J, fun j => s (e.symm j), fun j => c (e.symm j),
    fun j => hI.inter (ordConnected_iInter fun k => ordConnected_iInter fun _ =>
      ordConnected_affine_le _ _), ?_, fun j τ hτ => ?_⟩
  · apply subset_antisymm
    · intro τ hτ
      obtain ⟨k, hk, hmin⟩ := S.exists_mem_eq_inf' hS fun k => s k * τ + c k
      refine mem_iUnion.mpr ⟨e ⟨k, hk⟩, hτ, mem_iInter₂.mpr fun k' hk' => ?_⟩
      have h := hmin ▸ S.inf'_le (fun k => s k * τ + c k) hk'
      change (s (e.symm (e ⟨k, hk⟩)) - s k') * τ ≤ c k' - c (e.symm (e ⟨k, hk⟩))
      rw [e.symm_apply_apply]
      change s k * τ + c k ≤ s k' * τ + c k' at h
      linarith
    · exact iUnion_subset fun j => inter_subset_left
  · apply le_antisymm (S.inf'_le _ (e.symm j).2)
    refine Finset.le_inf' _ _ fun k hk => ?_
    have h := mem_iInter₂.mp hτ.2 k hk
    change (s (e.symm j) - s k) * τ ≤ c k - c (e.symm j) at h
    linarith

/-- A difference of continuous piecewise affine functions with finitely many pieces is one. -/
theorem PiecewiseAffineOn.sub {I : Set ℝ} (hI : I.OrdConnected) {f g : ℝ → ℝ}
    (hf : PiecewiseAffineOn I f) (hg : PiecewiseAffineOn I g) :
    PiecewiseAffineOn I fun τ => f τ - g τ := by
  obtain ⟨hc, m, J, s, c, hJ, hcov, hfit⟩ := piecewiseAffineFamilyOn_of_forall hI
    (v := fun τ (i : Bool) => if i then f τ else g τ) fun i => by cases i <;> simpa
  refine ⟨hf.1.sub hg.1, m, J, fun j => s j true - s j false, fun j => c j true - c j false,
    hJ, hcov, fun j τ hτ => ?_⟩
  have ht := congrFun (hfit j τ hτ) true
  have hf' := congrFun (hfit j τ hτ) false
  simp only [ite_true, Bool.false_eq_true, ite_false] at ht hf'
  change f τ - g τ = _
  rw [ht, hf']
  ring

/-- Agreement on `I` transfers the property. -/
theorem PiecewiseAffineOn.congr {I : Set ℝ} {f g : ℝ → ℝ} (hf : PiecewiseAffineOn I f)
    (he : EqOn f g I) : PiecewiseAffineOn I g := by
  obtain ⟨hc, m, J, s, c, hJ, hcov, hfit⟩ := hf
  refine ⟨hc.congr he.symm, m, J, s, c, hJ, hcov, fun j τ hτ => ?_⟩
  have hτI : τ ∈ I := hcov ▸ mem_iUnion.mpr ⟨j, hτ⟩
  rw [← he hτI, hfit j τ hτ]

end Piecewise

/-- **(5.12).** Specialization commutes with matrix products and determinants. -/
theorem matrix_specialization {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K]
    [IsFractionRing 𝕀 K] {Ksp : Type*} [Field Ksp] (φ : 𝕀 →+* Ksp) {σ : Type*}
    {l m p : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (P : Matrix l m (specRing K φ σ)) (Q : Matrix m p (specRing K φ σ))
    (R : Matrix l l (specRing K φ σ)) :
    (P * Q).map (specMap K φ σ) = P.map (specMap K φ σ) * Q.map (specMap K φ σ) ∧
      specMap K φ σ R.det = (R.map (specMap K φ σ)).det :=
  ⟨Matrix.map_mul, (specMap K φ σ).map_det R⟩

variable {𝕀 : Type*} [CommRing 𝕀] {K : Type*} [Field K] [Algebra 𝕀 K] [IsFractionRing 𝕀 K]
  {Ksp : Type*} [Field Ksp] {φ : 𝕀 →+* Ksp} {σ : Type*} [Fintype σ]

/-- On a polynomial with coefficients in `K` and `τ ≥ 0`, `ν_τ` is the least of the affine
functions `τ ord(c_α) + α · γ` of `τ`. -/
theorem specGauss_algebraMap (ord : AddValuation K (WithTop ℝ)) (γ : σ → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) {P : MvPolynomial σ K} (hP : P ≠ 0) :
    specGauss ord γ τ (algebraMap _ (FractionRing (MvPolynomial σ K)) P) =
      ↑(P.support.inf' (support_nonempty.mpr hP) fun m =>
        τ * val0 ord (P.coeff m) + gaussCosts γ m) := by
  rw [specGauss, weightedGaussFrac_algebraMap, Finset.coe_inf']
  refine Finset.inf_congr rfl fun m hm => ?_
  rw [weightedTerm, scaledValuation_apply ord hτ (mem_support_iff.mp hm)]
  rfl

private theorem specGauss_ne_top (ord : AddValuation K (WithTop ℝ)) (γ : σ → ℝ) (τ : ℝ)
    {f : FractionRing (MvPolynomial σ K)} (hf : f ≠ 0) : specGauss ord γ τ f ≠ ⊤ :=
  (specGauss ord γ τ).ne_top_iff.mpr hf

/-- **Lemma 5.13 (i).** For every nonzero `f ∈ K_gen(q)`, `τ ↦ ν_τ(f)` is continuous and
piecewise affine with finitely many pieces on `[0, ∞)`. -/
theorem coefficient_affine (ord : AddValuation K (WithTop ℝ)) (γ : σ → ℝ)
    {f : FractionRing (MvPolynomial σ K)} (hf : f ≠ 0) :
    PiecewiseAffineOn (Ici 0) fun τ => val0 (specGauss ord γ τ) f := by
  obtain ⟨A, B, hB, he⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) f
  have hB0 : B ≠ 0 := nonZeroDivisors.ne_zero hB
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact hf (by rw [← he, map_zero, zero_div])
  have hpoly (P : MvPolynomial σ K) (hP : P ≠ 0) :
      PiecewiseAffineOn (Ici 0) fun τ =>
        P.support.inf' (support_nonempty.mpr hP) fun m =>
          val0 ord (P.coeff m) * τ + gaussCosts γ m :=
    piecewiseAffineOn_inf' ordConnected_Ici _ _ _ _
  refine ((hpoly A hA0).sub ordConnected_Ici (hpoly B hB0)).congr fun τ hτ => ?_
  have hτ' : (0 : ℝ) ≤ τ := hτ
  change _ = val0 (specGauss ord γ τ) f
  rw [← he, val0, AddValuation.map_div, specGauss_algebraMap ord γ hτ' hA0,
    specGauss_algebraMap ord γ hτ' hB0, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    WithTop.untopD_coe]
  simp only [mul_comm τ]

end

end Counting.Spec
