module

public import SchubertCounting.Paper.CountingPerturbMatchingDet
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.LexOrder

/-!
# The block matching rule, the inverse blocks

Suppose also that every scalar cofactor of `M` with a matching has a unique least cost matching
(`CofUnique`) and that every `B i j` has constant term `I_h`. Then each block `(M̃⁻¹)_{ij}` is
zero when `(M⁻¹)_{ij} = 0`, and otherwise becomes integral on division by `(M⁻¹)_{ij}`
(`inv_blockPert`).

Proof: an entry of the inverse block `(i, j)` has numerator a cofactor of `M̃`
deleting one row of block `j` and one column of block `i`; adjoining the extra edge `i → j`,
every term splits into `h - 1` full matchings and one matching of the scalar cofactor
(`blockCost_erase`), so it has value at least `(h - 1) δ + δ'`. The normalized denominator
`det M̃ / (det M)^h` is integral with constant term of value `0`, so
its reciprocal is integral (`inv_mem_intSeries`).
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries LinearOrderedAddCommGroupWithTop Equiv

variable {K Γ₀ σ ι : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} [Fintype ι] [DecidableEq ι]

/-- **The reciprocal of an integral series whose constant term has value `0` is integral.** -/
theorem inv_mem_intSeries {u : MvPowerSeries σ K} (hu : u ∈ intSeries v σ)
    (h0 : v (constantCoeff u) = 0) : u⁻¹ ∈ intSeries v σ := by
  classical
  have hinv : v (constantCoeff u)⁻¹ = 0 := by rw [AddValuation.map_inv, h0, neg_zero]
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs
    · exact hinv.ge
    · rw [AddValuation.map_mul, AddValuation.map_neg, hinv, zero_add]
      refine AddValuation.map_le_sum v fun x hx => ?_
      split_ifs with hlt
      · rw [AddValuation.map_mul]; exact add_nonneg (hu _) (ih _ hlt)
      · rw [AddValuation.map_zero]; exact le_top

/-- The adjugate as a sum over the permutations sending `i` to `j`. -/
theorem adjugate_eq_sum {R : Type*} [CommRing R] (A : Matrix ι ι R) (i j : ι) :
    A.adjugate i j = ∑ π ∈ univ.filter (fun π : Perm ι => π i = j),
      (Perm.sign π : R) * ∏ x ∈ univ.erase i, A (π x) x := by
  rw [Matrix.adjugate_apply, Matrix.det_apply', sum_filter]
  refine sum_congr rfl fun π _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have hrest : ∏ x ∈ univ.erase i, (A.updateRow j (Pi.single i 1)) (π x) x =
      ∏ x ∈ univ.erase i, if π x = j then 0 else A (π x) x := by
    refine prod_congr rfl fun x hx => ?_
    by_cases hx' : π x = j
    · simp only [hx', ↓reduceIte, Matrix.updateRow_self, Pi.single_eq_of_ne (ne_of_mem_erase hx)]
    · simp only [hx', ↓reduceIte, Matrix.updateRow_ne hx']
  rw [hrest]
  split_ifs with hπ
  · rw [hπ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    congr 1
    refine prod_congr rfl fun x hx => ?_
    have : π x ≠ j := fun e => ne_of_mem_erase hx (π.injective (e.trans hπ.symm))
    simp only [this, ↓reduceIte]
  · rw [Matrix.updateRow_ne hπ]
    have : ∃ x ∈ univ.erase i, π x = j := ⟨π.symm j, by
      refine mem_erase.2 ⟨fun e => hπ ?_, mem_univ _⟩
      rw [← e, Equiv.apply_symm_apply], Equiv.apply_symm_apply π j⟩
    obtain ⟨x, hx, hxj⟩ := this
    rw [prod_eq_zero hx (by simp [hxj]), mul_zero, mul_zero]

variable (v) in
/-- The scalar cofactor of `M` deleting column `i` and row `j` has a unique least cost matching,
or none at all: among the permutations `ρ` with `ρ i = j` (the matchings of that cofactor), if
some has finite cost then one has cost strictly below all others. -/
def CofUnique (M : Matrix ι ι K) (i j : ι) : Prop :=
  (∃ ρ : Perm ι, ρ i = j ∧ minorCost v M ρ i ≠ ⊤) →
    ∃ ρ₀ : Perm ι, ρ₀ i = j ∧ minorCost v M ρ₀ i ≠ ⊤ ∧
      ∀ ρ : Perm ι, ρ i = j → ρ ≠ ρ₀ → minorCost v M ρ₀ i < minorCost v M ρ i

omit [Fintype ι] [DecidableEq ι] in
/-- The value of a finite product is the sum of the values. -/
theorem val_finset_prod {α : Type*} (s : Finset α) (f : α → K) :
    v (∏ x ∈ s, f x) = ∑ x ∈ s, v (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, AddValuation.map_mul, ih]

/-- The value of the product along a matching off the column `i` is the cost of the cofactor
matching. -/
theorem val_prod_erase (M : Matrix ι ι K) (ρ : Perm ι) (i : ι) :
    v (∏ x ∈ univ.erase i, M (ρ x) x) = minorCost v M ρ i := by
  rw [minorCost]
  induction (univ.erase i) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, AddValuation.map_mul, ih]

/-- **The cofactor has the value of its least matching.** -/
theorem val_adjugate_le {M : Matrix ι ι K} {i j : ι} (hc : CofUnique v M i j) (ρ : Perm ι)
    (hρ : ρ i = j) : v (M.adjugate i j) ≤ minorCost v M ρ i := by
  rw [adjugate_eq_sum]
  by_cases hfin : ∃ ρ : Perm ι, ρ i = j ∧ minorCost v M ρ i ≠ ⊤
  · obtain ⟨ρ₀, hρ₀, hfin₀, hlt⟩ := hc hfin
    have e : ∑ π ∈ univ.filter (fun π : Perm ι => π i = j),
        (Perm.sign π : K) * ∏ x ∈ univ.erase i, M (π x) x =
        (Perm.sign ρ₀ : K) * ∏ x ∈ univ.erase i, M (ρ₀ x) x +
        ∑ π ∈ (univ.filter (fun π : Perm ι => π i = j)).erase ρ₀,
          (Perm.sign π : K) * ∏ x ∈ univ.erase i, M (π x) x :=
      (add_sum_erase (univ.filter fun π : Perm ι => π i = j)
        (fun π => (Perm.sign π : K) * ∏ x ∈ univ.erase i, M (π x) x) (by simp [hρ₀])).symm
    have h1 : v ((Perm.sign ρ₀ : K) * ∏ x ∈ univ.erase i, M (ρ₀ x) x) = minorCost v M ρ₀ i := by
      rw [val_sign, val_prod_erase]
    have h2 : minorCost v M ρ₀ i < v (∑ π ∈ (univ.filter (fun π : Perm ι => π i = j)).erase ρ₀,
          (Perm.sign π : K) * ∏ x ∈ univ.erase i, M (π x) x) := by
      refine AddValuation.map_lt_sum v hfin₀ fun π hπ => ?_
      rw [val_sign, val_prod_erase]
      have hπ' := mem_erase.1 hπ
      exact hlt π (mem_filter.1 hπ'.2).2 hπ'.1
    rw [e, AddValuation.map_add_eq_of_lt_left v (h1 ▸ h2), h1]
    by_cases h : ρ = ρ₀
    · rw [h]
    · exact (hlt ρ hρ h).le
  · push Not at hfin
    rw [hfin ρ hρ]
    exact le_top

/-- `det M̃ = C((det M)^h) u` with `u` integral, `u` with integral inverse. -/
theorem exists_det_blockPert {M : Matrix ι ι K} {σ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀) {h : ℕ}
    {B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ i j a b, B i j a b ∈ intSeries v σ) (hB0 : ∀ i j, (B i j).map constantCoeff = 1) :
    ∃ w ∈ intSeries v σ, (blockPert M B).det * (C ((M.det ^ h)⁻¹) * w) = 1 := by
  obtain ⟨hu, hpos⟩ := det_blockPert hM hB
  set u := C ((M.det ^ h)⁻¹) * (blockPert M B).det
  have hc1 : constantCoeff (∏ j, (B (σ₀ j) j).det) = 1 := by
    rw [map_prod]
    refine prod_eq_one fun j _ => ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hB0, Matrix.det_one]
  have hu0 : v (constantCoeff u) = 0 := by
    have hp := hpos 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc1] at hp
    have : constantCoeff u = 1 + (constantCoeff u - 1) := by ring
    rw [this, AddValuation.map_add_eq_of_lt_left v (by rw [AddValuation.map_one]; exact hp),
      AddValuation.map_one]
  have hne : constantCoeff u ≠ 0 := fun e => by
    rw [e, AddValuation.map_zero] at hu0; exact top_ne_zero hu0
  refine ⟨u⁻¹, inv_mem_intSeries hu hu0, ?_⟩
  have hD : (M.det ^ h) ≠ 0 := pow_ne_zero _ (det_ne_zero_of_unique hM)
  have e1 : (blockPert M B).det = C (M.det ^ h) * u := by
    simp only [u]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hD, map_one, one_mul]
  rw [e1, mul_comm (C ((M.det ^ h)⁻¹)), ← mul_assoc, mul_assoc (C (M.det ^ h)),
    MvPowerSeries.mul_inv_cancel u hne, mul_one, ← map_mul, mul_inv_cancel₀ hD, map_one]

/-- **The block matching rule, inverse blocks.** If moreover every scalar cofactor with a matching
has a unique least cost matching and every `B i j` has constant term `I_h`, then each block
`(M̃⁻¹)_{ij}` vanishes when `(M⁻¹)_{ij} = 0` and otherwise becomes integral on division by
`(M⁻¹)_{ij}`. -/
theorem inv_blockPert {M : Matrix ι ι K} {σ₀ : Perm ι} (hM : IsUniqueLeast v M σ₀) {h : ℕ}
    {B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ i j a b, B i j a b ∈ intSeries v σ) (hB0 : ∀ i j, (B i j).map constantCoeff = 1)
    (hcof : ∀ i j, CofUnique v M i j) (a b : Fin h) (i j : ι) :
    (M⁻¹ i j = 0 → (blockPert M B)⁻¹ (a, i) (b, j) = 0) ∧
      (M⁻¹ i j ≠ 0 → C ((M⁻¹ i j)⁻¹) * (blockPert M B)⁻¹ (a, i) (b, j) ∈ intSeries v σ) := by
  obtain ⟨w, hw, hdw⟩ := exists_det_blockPert hM hB hB0
  have hD := det_ne_zero_of_unique hM
  have hv := (val_det_sub_lt hM).2
  have hunit : IsUnit (blockPert M B).det := IsUnit.of_mul_eq_one _ hdw
  have hinvd : Ring.inverse (blockPert M B).det = C ((M.det ^ h)⁻¹) * w := by
    calc Ring.inverse (blockPert M B).det =
        Ring.inverse (blockPert M B).det * ((blockPert M B).det * (C ((M.det ^ h)⁻¹) * w)) := by
          rw [hdw, mul_one]
      _ = C ((M.det ^ h)⁻¹) * w := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]
  have hent : (blockPert M B)⁻¹ (a, i) (b, j) =
      C ((M.det ^ h)⁻¹) * w * (blockPert M B).adjugate (a, i) (b, j) := by
    rw [Matrix.inv_def, Matrix.smul_apply, hinvd, smul_eq_mul]
  have hMinv : M⁻¹ i j = M.adjugate i j / M.det := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, div_eq_inv_mul]
  -- the value bound for each cofactor term
  have hterm : ∀ π : Perm (Fin h × ι), π (a, i) = (b, j) →
      (h - 1) • matchCost v M σ₀ + v (M.adjugate i j) ≤
        v (∏ x ∈ univ.erase (a, i), M (π x).2 x.2) := by
    intro π hπ
    obtain ⟨ρ, hρ, hle⟩ := blockCost_erase hM π (a, i)
    rw [hπ] at hρ
    refine le_trans (add_le_add_right (val_adjugate_le (hcof i j) ρ hρ) _) (hle.trans ?_)
    rw [val_finset_prod]
  have hadj : (blockPert M B).adjugate (a, i) (b, j) =
      ∑ π ∈ univ.filter (fun π : Perm (Fin h × ι) => π (a, i) = (b, j)),
        C ((Perm.sign π : K) * ∏ x ∈ univ.erase (a, i), M (π x).2 x.2) *
          ∏ x ∈ univ.erase (a, i), B (π x).2 x.2 (π x).1 x.1 := by
    rw [adjugate_eq_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [map_mul, map_intCast, mul_assoc, map_prod, ← prod_mul_distrib]
    rfl
  constructor
  · intro h0
    have hadj0 : M.adjugate i j = 0 := by
      rw [hMinv, div_eq_zero_iff] at h0
      exact h0.resolve_right hD
    rw [hent, hadj]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun π hπ => ?_)
    have hle := hterm π (mem_filter.1 hπ).2
    rw [hadj0, AddValuation.map_zero, add_top, top_le_iff,
      AddValuation.top_iff] at hle
    rw [hle, mul_zero, map_zero, zero_mul]
  · intro hne
    have hadj0 : M.adjugate i j ≠ 0 := fun e => hne (by rw [hMinv, e, zero_div])
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, (Nat.succ_pred_eq_of_pos (Fin.pos a)).symm⟩
    rw [hent, hadj, mul_sum, mul_sum]
    refine Subring.sum_mem _ fun π hπ => ?_
    have e : C ((M⁻¹ i j)⁻¹) * (C ((M.det ^ (k + 1))⁻¹) * w *
        (C ((Perm.sign π : K) * ∏ x ∈ univ.erase (a, i), M (π x).2 x.2) *
          ∏ x ∈ univ.erase (a, i), B (π x).2 x.2 (π x).1 x.1)) =
        w * C ((Perm.sign π : K) * ((∏ x ∈ univ.erase (a, i), M (π x).2 x.2) /
          (M.det ^ k * M.adjugate i j))) *
          ∏ x ∈ univ.erase (a, i), B (π x).2 x.2 (π x).1 x.1 := by
      rw [hMinv]
      have : (M.adjugate i j / M.det)⁻¹ * (M.det ^ (k + 1))⁻¹ * ((Perm.sign π : K) *
          ∏ x ∈ univ.erase (a, i), M (π x).2 x.2) = (Perm.sign π : K) *
          ((∏ x ∈ univ.erase (a, i), M (π x).2 x.2) / (M.det ^ k * M.adjugate i j)) := by
        field_simp
        ring
      rw [← this]
      simp only [map_mul]
      ring
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ hw (C_mem_intSeries ?_))
      (Subring.prod_mem _ fun x _ => hB _ _ _ _)
    rw [val_sign]
    refine val_div_nonneg ?_ ?_
    · rw [AddValuation.ne_top_iff]
      exact mul_ne_zero (pow_ne_zero _ hD) hadj0
    · rw [AddValuation.map_mul, AddValuation.map_pow, hv]
      exact hterm π (mem_filter.1 hπ).2

end Counting
