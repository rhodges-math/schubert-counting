module

public import SchubertCounting.Paper.CountingGaussTransferWeight
public import SchubertCounting.Paper.CountingCentralMultivarOre

/-! # Weighted Gauss valuation for polynomials over a valued division ring -/

@[expose] public section

namespace Counting.CentralMultivar

open MvPolynomial Finset LinearOrderedAddCommGroupWithTop

variable {K Γ σ : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]
variable (v : AddValuation K (WithTop Γ)) (ω : (σ →₀ ℕ) →+ Γ)

open scoped Classical in
private theorem coefficient_one (m : σ →₀ ℕ) :
    (1 : Polys K σ).coeff m = if 0 = m then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

open scoped Classical in
private theorem coefficient_mul (f g : Polys K σ) (m : σ →₀ ℕ) :
    (f * g).coeff m = ∑ p ∈ antidiagonal m, f.coeff p.1 * g.coeff p.2 :=
  AddMonoidAlgebra.coeff_mul_antidiag f g m _ mem_antidiagonal

/-- The coefficient value plus the monomial weight of one term. -/
def weightedTerm (f : Polys K σ) (m : σ →₀ ℕ) : WithTop Γ :=
  v (f.coeff m) + (ω m : WithTop Γ)

/-- The least weighted term of a polynomial. -/
def weightedGauss (f : Polys K σ) : WithTop Γ :=
  f.coeff.support.inf (weightedTerm v ω f)

/-- The weighted value is bounded below by any common lower bound for the terms. -/
theorem le_weightedGauss_iff {f : Polys K σ} {b : WithTop Γ} :
    b ≤ weightedGauss v ω f ↔ ∀ m, b ≤ weightedTerm v ω f m := by
  rw [weightedGauss, Finset.le_inf_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ f.coeff.support
    · exact h m hm
    · simp [weightedTerm, Finsupp.notMem_support_iff.mp hm]
  · exact fun h m _ => h m

/-- A term bounds the weighted value of the polynomial from above. -/
theorem weightedGauss_le_term (f : Polys K σ) (m : σ →₀ ℕ) :
    weightedGauss v ω f ≤ weightedTerm v ω f m :=
  (le_weightedGauss_iff v ω).mp le_rfl m

/-- Zero has no terms and has infinite weighted value. -/
@[simp] theorem weightedGauss_zero : weightedGauss v ω (0 : Polys K σ) = ⊤ := by
  simp [weightedGauss]

/-- A weighted term has infinite value exactly when its coefficient is zero. -/
@[simp] theorem weightedTerm_eq_top {f : Polys K σ} {m : σ →₀ ℕ} :
    weightedTerm v ω f m = ⊤ ↔ f.coeff m = 0 := by
  simp [weightedTerm, AddValuation.top_iff]

/-- The least value of a nonzero polynomial is attained by a nonzero term. -/
theorem exists_weightedGauss_eq {f : Polys K σ} (hf : f ≠ 0) :
    ∃ m ∈ f.coeff.support, weightedGauss v ω f = weightedTerm v ω f m := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_inf _
    (Finsupp.support_nonempty_iff.mpr fun h => hf (AddMonoidAlgebra.ext h)) (weightedTerm v ω f)
  exact ⟨m, hm, he⟩

private theorem gauss_ne_top {f : Polys K σ} (hf : f ≠ 0) :
    weightedGauss v ω f ≠ ⊤ := by
  obtain ⟨m, hm, he⟩ := exists_weightedGauss_eq v ω hf
  rw [he]
  exact fun hh => (Finsupp.mem_support_iff.mp hm) ((weightedTerm_eq_top v ω).mp hh)

/-- The weighted Gauss value of the constant polynomial `1` is zero. -/
theorem gauss_one : weightedGauss v ω (1 : Polys K σ) = 0 := by
  classical
  apply le_antisymm
  · simpa [weightedTerm, coefficient_one] using
      weightedGauss_le_term v ω (1 : Polys K σ) 0
  · refine (le_weightedGauss_iff v ω).mpr fun m => ?_
    simp only [weightedTerm, coefficient_one]
    split_ifs with hm
    · subst m
      simp
    · simp

/-- The weighted Gauss value of a sum is at least the minimum of the values of the summands. -/
theorem gauss_add (f g : Polys K σ) :
    min (weightedGauss v ω f) (weightedGauss v ω g) ≤ weightedGauss v ω (f + g) := by
  refine (le_weightedGauss_iff v ω).mpr fun m => ?_
  calc
    min (weightedGauss v ω f) (weightedGauss v ω g) ≤
        min (weightedTerm v ω f m) (weightedTerm v ω g m) :=
      min_le_min (weightedGauss_le_term v ω f m) (weightedGauss_le_term v ω g m)
    _ ≤ weightedTerm v ω (f + g) m := by
      have he : (f + g).coeff m = f.coeff m + g.coeff m := by simp
      rw [weightedTerm, weightedTerm, weightedTerm, he, min_add_add_right]
      exact add_le_add (AddValuation.map_add v _ _) le_rfl

private theorem weightedTerm_prod (f g : Polys K σ) (i j : σ →₀ ℕ) :
    v (f.coeff i * g.coeff j) + (ω (i + j) : WithTop Γ) =
      weightedTerm v ω f i + weightedTerm v ω g j := by
  rw [AddValuation.map_mul, map_add, WithTop.coe_add, weightedTerm, weightedTerm]
  ac_rfl

private theorem le_gauss_mul (f g : Polys K σ) :
    weightedGauss v ω f + weightedGauss v ω g ≤ weightedGauss v ω (f * g) := by
  classical
  refine (le_weightedGauss_iff v ω).mpr fun m => ?_
  rw [weightedTerm, coefficient_mul]
  have hweight : (↑(ω m) : WithTop Γ) ≠ ⊤ := by simp
  have h : weightedGauss v ω f + weightedGauss v ω g + -(ω m : WithTop Γ) ≤
      v (∑ x ∈ antidiagonal m, f.coeff x.1 * g.coeff x.2) := by
    refine AddValuation.map_le_sum v fun x hx => ?_
    apply (add_le_add_iff_left_of_ne_top hweight).mp
    rw [neg_add_cancel_right_of_ne_top hweight, ← mem_antidiagonal.mp hx, weightedTerm_prod]
    exact add_le_add (weightedGauss_le_term v ω f _) (weightedGauss_le_term v ω g _)
  simpa only [neg_add_cancel_right_of_ne_top hweight] using add_le_add h
    (le_refl (ω m : WithTop Γ))

private theorem exists_extreme (o : MonomialOrder σ) {f : Polys K σ} (hf : f ≠ 0) :
    ∃ i, weightedTerm v ω f i = weightedGauss v ω f ∧
      ∀ j, weightedTerm v ω f j = weightedGauss v ω f → o.toSyn j ≤ o.toSyn i := by
  classical
  let S := f.coeff.support.filter fun i => weightedTerm v ω f i = weightedGauss v ω f
  have hs : S.Nonempty := by
    obtain ⟨i, hi, he⟩ := exists_weightedGauss_eq v ω hf
    exact ⟨i, by simp only [S, mem_filter, hi, he, and_self]⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image o.toSyn hs
  refine ⟨i, (mem_filter.mp hi).2, fun j hj => hmax j (mem_filter.mpr ⟨?_, hj⟩)⟩
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact gauss_ne_top v ω hf (hj ▸ (weightedTerm_eq_top v ω).mpr hz)

private theorem weighted_lt_of_extreme (o : MonomialOrder σ) {f : Polys K σ} {i j : σ →₀ ℕ}
    (hmax : ∀ k, weightedTerm v ω f k = weightedGauss v ω f → o.toSyn k ≤ o.toSyn i)
    (hij : o.toSyn i < o.toSyn j) : weightedGauss v ω f < weightedTerm v ω f j :=
  lt_of_le_of_ne (weightedGauss_le_term v ω f j) fun he => hij.not_ge (hmax j he.symm)

private theorem weighted_term_strict (o : MonomialOrder σ) (f g : Polys K σ)
    {i j : σ →₀ ℕ} {x : (σ →₀ ℕ) × (σ →₀ ℕ)}
    (hne : x ≠ (i, j)) (hxy : x.1 + x.2 = i + j)
    (hmaxi : ∀ k, weightedTerm v ω f k = weightedGauss v ω f → o.toSyn k ≤ o.toSyn i)
    (hmaxj : ∀ k, weightedTerm v ω g k = weightedGauss v ω g → o.toSyn k ≤ o.toSyn j)
    (hf : weightedGauss v ω f ≠ ⊤) (hg : weightedGauss v ω g ≠ ⊤) :
    weightedGauss v ω f + weightedGauss v ω g <
      weightedTerm v ω f x.1 + weightedTerm v ω g x.2 := by
  have hsyn : o.toSyn x.1 + o.toSyn x.2 = o.toSyn i + o.toSyn j := by
    simp only [← map_add, hxy]
  rcases lt_trichotomy (o.toSyn x.1) (o.toSyn i) with h | h | h
  · have h' : o.toSyn j < o.toSyn x.2 := by
      by_contra hle
      have := add_lt_add_of_lt_of_le h (not_lt.mp hle)
      rw [hsyn] at this
      exact lt_irrefl _ this
    calc
      weightedGauss v ω f + weightedGauss v ω g <
          weightedGauss v ω f + weightedTerm v ω g x.2 :=
        (add_lt_add_iff_right_of_ne_top hf).mpr (weighted_lt_of_extreme v ω o hmaxj h')
      _ ≤ _ := add_le_add (weightedGauss_le_term v ω f _) le_rfl
  · have he := o.toSyn.injective h
    exact (hne (Prod.ext he (by simpa [he] using hxy))).elim
  · calc
      weightedGauss v ω f + weightedGauss v ω g <
          weightedTerm v ω f x.1 + weightedGauss v ω g :=
        (add_lt_add_iff_left_of_ne_top hg).mpr (weighted_lt_of_extreme v ω o hmaxi h)
      _ ≤ _ := add_le_add le_rfl (weightedGauss_le_term v ω g _)

private theorem gauss_mul_of_order (o : MonomialOrder σ) (f g : Polys K σ) :
    weightedGauss v ω (f * g) = weightedGauss v ω f + weightedGauss v ω g := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨i, hi, hmaxi⟩ := exists_extreme v ω o hf
  obtain ⟨j, hj, hmaxj⟩ := exists_extreme v ω o hg
  let c := f.coeff i * g.coeff j
  let A := (antidiagonal (i + j)).erase (i, j)
  have hcost : v c + (ω (i + j) : WithTop Γ) = weightedGauss v ω f + weightedGauss v ω g := by
    rw [show c = f.coeff i * g.coeff j from rfl, weightedTerm_prod, hi, hj]
  have hsum := add_ne_top.mpr ⟨gauss_ne_top v ω hf, gauss_ne_top v ω hg⟩
  rw [← hcost] at hsum
  have hnc : v c ≠ ⊤ := (add_ne_top.mp hsum).1
  have hrest : v c < v (∑ x ∈ A, f.coeff x.1 * g.coeff x.2) := by
    apply AddValuation.map_lt_sum v hnc
    intro x hx
    obtain ⟨hne, hm⟩ := mem_erase.mp hx
    have hxy := mem_antidiagonal.mp hm
    have hw : (↑(ω (i + j)) : WithTop Γ) ≠ ⊤ := by simp
    apply (add_lt_add_iff_left_of_ne_top hw).mp
    rw [hcost, ← hxy, weightedTerm_prod]
    exact weighted_term_strict v ω o f g hne hxy hmaxi hmaxj
      (gauss_ne_top v ω hf) (gauss_ne_top v ω hg)
  have hcoeff : (f * g).coeff (i + j) = c + ∑ x ∈ A, f.coeff x.1 * g.coeff x.2 := by
    rw [coefficient_mul]
    have hij : (i, j) ∈ antidiagonal (i + j) := mem_antidiagonal.mpr rfl
    exact (add_sum_erase _ (fun x => f.coeff x.1 * g.coeff x.2) hij).symm
  refine le_antisymm ?_ (le_gauss_mul v ω f g)
  have hle := weightedGauss_le_term v ω (f * g) (i + j)
  rwa [weightedTerm, hcoeff, AddValuation.map_add_eq_of_lt_left v hrest, hcost] at hle

variable [Fintype σ]

/-- The weighted Gauss value is an additive valuation on polynomials. -/
noncomputable def weightedGaussVal : AddValuation (Polys K σ) (WithTop Γ) :=
  AddValuation.of (weightedGauss v ω) (weightedGauss_zero v ω) (gauss_one v ω)
    (gauss_add v ω) fun f g => by
      let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ)
        (Fintype.equivFin σ).injective
      have : WellFoundedGT σ := Finite.to_wellFoundedGT
      exact gauss_mul_of_order v ω MonomialOrder.lex f g

/-- The valuation on a polynomial takes the least weighted term. -/
theorem weightedGaussVal_apply (f : Polys K σ) :
    weightedGaussVal v ω f = weightedGauss v ω f := rfl

end Counting.CentralMultivar
