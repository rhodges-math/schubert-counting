module

public import SchubertCounting.Paper.CountingPerturbCenterInverse
public import SchubertCounting.Paper.CountingPerturbValued

/-! # The formal inverse, its uniqueness and its integrality

Let `F` be a formal map in the variables `σ` without constant terms whose linear part has an
inverse `A'`. The degree recursion `formalInv A' F` is a two-sided formal inverse and the only
right inverse without constant terms (`formal_inverse`). It commutes with every ring map of the
coefficients (`map_formalInv`), so it has its coefficients in every subring containing those of
`F` and of `A'` (`coeff_formalInv_mem`). Over a valued field: **if `F` is integral and its linear
part has an integral inverse, then the formal inverse is integral** (`formalInv_mem_intSeries`):
an invertible reduction gives an integral formal inverse by recursion on degree.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
/-- Substituting the variables themselves leaves a series unchanged. -/
theorem subst_X_self (f : MvPowerSeries σ R) : f.subst (X : σ → MvPowerSeries σ R) = f :=
  congrFun subst_self f

/-- **The formal inverse.** A formal map `F` without constant terms whose linear part has an
inverse `A'` has the formal inverse `G = formalInv A' F`: `G` has no constant terms, `F(G) = X`,
`G(F) = X`, the linear part of `G` is `A'`, and `G` is the only list without constant terms with
`F(G) = X`. -/
theorem formal_inverse {A' : Matrix σ σ R} {F : σ → MvPowerSeries σ R}
    (hF : ∀ i, constantCoeff (F i) = 0) (hA : linPart F * A' = 1) :
    (∀ i, constantCoeff (formalInv A' F i) = 0) ∧
    (∀ i, (F i).subst (formalInv A' F) = X i) ∧
    (∀ i, (formalInv A' F i).subst F = X i) ∧
    linPart (formalInv A' F) = A' ∧
    ∀ G : σ → MvPowerSeries σ R, (∀ i, constantCoeff (G i) = 0) →
      (∀ i, (F i).subst G = X i) → G = formalInv A' F := by
  set G := formalInv A' F with hGdef
  have hG0 : ∀ i, constantCoeff (G i) = 0 := fun i =>
    ordGe_one_iff.mp (ordGe_one_formalInv (A' := A') hF i)
  have hGs : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have hFs : HasSubst F := hasSubst_of_constantCoeff_zero hF
  have hFG := subst_formalInv hF hA
  have hlin : linPart G = A' := linPart_formalInv hF
  -- the inverse of `G`
  have hA2 : linPart G * linPart F = 1 := by rw [hlin]; exact mul_eq_one_comm.mp hA
  set H := formalInv (linPart F) G
  have hH0 : ∀ i, constantCoeff (H i) = 0 := fun i =>
    ordGe_one_iff.mp (ordGe_one_formalInv (A' := linPart F) hG0 i)
  have hHs : HasSubst H := hasSubst_of_constantCoeff_zero hH0
  have hGH : ∀ i, (G i).subst H = X i := subst_formalInv hG0 hA2
  have hHF : H = F := by
    funext i
    calc H i = (X i : MvPowerSeries σ R).subst H := (subst_X hHs i).symm
      _ = ((F i).subst G).subst H := by rw [hFG]
      _ = (F i).subst (fun s => (G s).subst H) := subst_comp_subst_apply hGs hHs _
      _ = (F i).subst (X : σ → MvPowerSeries σ R) := by
          congr 1; funext s; exact hGH s
      _ = F i := subst_X_self _
  refine ⟨hG0, hFG, fun i => ?_, hlin, fun G' hG'0 hG' => ?_⟩
  · rw [← hHF]; exact hGH i
  · have hG's : HasSubst G' := hasSubst_of_constantCoeff_zero hG'0
    funext i
    calc G' i = (X i : MvPowerSeries σ R).subst G' := (subst_X hG's i).symm
      _ = ((G i).subst F).subst G' := by rw [← hHF, hGH]
      _ = (G i).subst (fun s => (F s).subst G') := subst_comp_subst_apply hFs hG's _
      _ = (G i).subst (X : σ → MvPowerSeries σ R) := by
          congr 1; funext s; exact hG' s
      _ = G i := subst_X_self _

omit [Fintype σ] [DecidableEq σ] in
/-- The linear part commutes with ring maps of the coefficients. -/
theorem linPart_map {S : Type*} [CommRing S] (φ : R →+* S) (F : σ → MvPowerSeries σ R) :
    linPart (fun i => (F i).map φ) = (linPart F).map φ := by
  ext i j
  simp [linPart, coeff_map]

/-- The formal inverse commutes with ring maps of the coefficients. -/
theorem map_formalInv {S : Type*} [CommRing S] (φ : R →+* S) {A' : Matrix σ σ R}
    {F : σ → MvPowerSeries σ R} (hF : ∀ i, constantCoeff (F i) = 0) (hA : linPart F * A' = 1) :
    (fun i => (formalInv A' F i).map φ) = formalInv (A'.map φ) (fun i => (F i).map φ) := by
  obtain ⟨hG0, hFG, -, -, -⟩ := formal_inverse hF hA
  have hF' : ∀ i, constantCoeff ((F i).map φ) = 0 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hF i, map_zero]
  have hA' : linPart (fun i => (F i).map φ) * A'.map φ = 1 := by
    rw [linPart_map, ← Matrix.map_mul, hA, Matrix.map_one φ (map_zero φ) (map_one φ)]
  refine (formal_inverse hF' hA').2.2.2.2 _ (fun i => ?_) (fun i => ?_)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hG0 i, map_zero]
  · have hs : HasSubst (formalInv A' F) := hasSubst_of_constantCoeff_zero hG0
    rw [← map_subst hs, hFG i, map_X]

/-- The coefficients of the formal inverse lie in every subring containing the coefficients of
`F` and the entries of `A'`. -/
theorem coeff_formalInv_mem {K : Type*} [CommRing K] (T : Subring K) {A' : Matrix σ σ K}
    {F : σ → MvPowerSeries σ K} (hF : ∀ i, constantCoeff (F i) = 0) (hA : linPart F * A' = 1)
    (hFT : ∀ i μ, coeff μ (F i) ∈ T) (hAT : ∀ i j, A' i j ∈ T) (i : σ) (μ : σ →₀ ℕ) :
    coeff μ (formalInv A' F i) ∈ T := by
  let F₀ : σ → MvPowerSeries σ T := fun i μ => ⟨coeff μ (F i), hFT i μ⟩
  let A₀ : Matrix σ σ T := fun i j => ⟨A' i j, hAT i j⟩
  have hF₀ : (fun i => (F₀ i).map T.subtype) = F := by
    funext i; ext μ; rw [coeff_map]; rfl
  have hA₀ : A₀.map T.subtype = A' := by ext i j; rfl
  have hinj : Function.Injective (fun M : Matrix σ σ T => M.map T.subtype) := fun M N h => by
    ext i j; exact congrFun (congrFun h i) j
  have hF0 : ∀ i, constantCoeff (F₀ i) = 0 := fun i => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (coeff_zero_eq_constantCoeff_apply (F i)).trans (hF i)
  have hAA : linPart F₀ * A₀ = 1 := by
    apply hinj
    simp only
    rw [Matrix.map_mul, ← linPart_map, hF₀, hA₀, hA,
      Matrix.map_one T.subtype (map_zero _) (map_one _)]
  have key := congrFun (map_formalInv T.subtype hF0 hAA) i
  rw [hF₀, hA₀] at key
  rw [← key, coeff_map]
  exact (coeff μ (formalInv A₀ F₀ i)).2

/-- **Integrality of the formal inverse.** Over a valued field, if a formal map without constant
terms is integral and its linear part has an integral inverse, then its formal inverse is
integral. -/
theorem formalInv_mem_intSeries {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
    {v : AddValuation K Γ₀} {A' : Matrix σ σ K} {F : σ → MvPowerSeries σ K}
    (hF : ∀ i, constantCoeff (F i) = 0) (hA : linPart F * A' = 1)
    (hFi : ∀ i, F i ∈ intSeries v σ) (hAi : ∀ i j, 0 ≤ v (A' i j)) (i : σ) :
    formalInv A' F i ∈ intSeries v σ := by
  let T : Subring K :=
    { carrier := {x | 0 ≤ v x}
      mul_mem' := fun {x y} hx hy => show 0 ≤ v (x * y) by
        rw [AddValuation.map_mul]; exact add_nonneg hx hy
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => le_trans (le_min hx hy) (v.map_add x y)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => show 0 ≤ v (-x) by rw [AddValuation.map_neg]; exact hx }
  exact fun μ => coeff_formalInv_mem T hF hA (fun i μ => hFi i μ) hAi i μ

end Counting
