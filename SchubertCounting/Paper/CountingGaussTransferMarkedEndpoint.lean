module

public import SchubertCounting.Paper.CountingGaussTransferAffineCoords
public import SchubertCounting.Paper.CountingTensorGaussCost
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Order.Filter.Finite

/-!
# Killing the positive-cost variables at a Gauss endpoint

A rational function of the retained variables has constant value along
the interpolation. The error in any specialized polynomial has positive
degree in the deleted variables and tends in value to infinity.
-/

@[expose] public section

namespace Counting.GaussSeries

open MvPolynomial Filter Set

variable {F σ τ : Type*} [Field F]
local notation "P" ι => MvPolynomial ι F
local notation "RF" ι => FractionRing (MvPolynomial ι F)

variable (f : σ → τ) (hf : Function.Injective f)

/-- The rational field of the retained variables embeds in the full
rational field by renaming. -/
noncomputable def renameFraction : (RF σ) →+* (RF τ) :=
  IsFractionRing.lift (g := (algebraMap (P τ) (RF τ)).comp (rename f).toRingHom)
    ((FaithfulSMul.algebraMap_injective (P τ) (RF τ)).comp (rename_injective f hf))

/-- Renaming the variables of a polynomial commutes with the inclusion into rational functions. -/
@[simp] theorem renameFraction_algebraMap (p : P σ) :
    renameFraction (F := F) f hf (algebraMap (P σ) (RF σ) p) =
      algebraMap (P τ) (RF τ) (rename f p) := by
  apply IsFractionRing.lift_algebraMap

/-- The cost of a renamed monomial is the cost for the pulled-back weights. -/
theorem gaussCosts_mapDomain {Γ : Type*} [AddCommGroup Γ] (w : τ → Γ) (m : σ →₀ ℕ) :
    gaussCosts w (m.mapDomain f) = gaussCosts (w ∘ f) m := by
  classical
  have he : (gaussCosts w).comp (Finsupp.mapDomain.addMonoidHom f) = gaussCosts (w ∘ f) := by
    apply Finsupp.addHom_ext
    intro i n
    simp [Finsupp.mapDomain.addMonoidHom, Finsupp.mapDomain_single]
  exact DFunLike.congr_fun he m

include hf in
/-- Renaming variables along an injection preserves weighted values if
it preserves their monomial costs. -/
theorem weightedGauss_rename_of_costs (ν : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (q : (σ →₀ ℕ) →+ ℝ)
    (h : ∀ m : σ →₀ ℕ, w (m.mapDomain f) = q m) (p : P σ) :
    weightedGauss ν w (rename f p) = weightedGauss ν q p := by
  classical
  simp only [weightedGauss, support_rename_of_injective hf, Finset.inf_image]
  apply Finset.inf_congr rfl
  intro m _
  simp only [Function.comp_apply, weightedTerm, coeff_rename_mapDomain f hf, h]

variable [Fintype σ] [Fintype τ] in
/-- The equality of weighted polynomial values extends to the rational fields. -/
theorem weightedGaussFrac_rename_of_costs (ν : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (q : (σ →₀ ℕ) →+ ℝ)
    (h : ∀ m : σ →₀ ℕ, w (m.mapDomain f) = q m) (x : RF σ) :
    weightedGaussFrac ν w (renameFraction f hf x) = weightedGaussFrac ν q x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (P σ) x
  simp only [div_eq_mul_inv, map_mul, map_inv₀, renameFraction_algebraMap, AddValuation.map_mul,
    AddValuation.map_inv, weightedGaussFrac_algebraMap, weightedGauss_rename_of_costs f hf ν w q h]

/-- Every monomial of the specialization error involves a deleted variable. -/
theorem support_killCompl_error (p : P τ) {m : τ →₀ ℕ}
    (hm : m ∈ (p - rename f (killCompl hf p)).support) :
    ¬ (↑m.support : Set τ) ⊆ range f := by
  intro h
  have hmap : (m.comapDomain f hf.injOn).mapDomain f = m :=
    m.mapDomain_comapDomain f hf h
  have he : (rename f (killCompl hf p)).coeff m = p.coeff m := by
    calc
      _ = (killCompl hf p).coeff (m.comapDomain f hf.injOn) := by
        nth_rw 1 [← hmap]
        exact coeff_rename_mapDomain f hf _ _
      _ = _ := by rw [coeff_killCompl, hmap]
  exact (mem_support_iff.mp hm) (by rw [AddMonoidAlgebra.coeff_sub, sub_apply, he, sub_self])

/-- Monomial degree in the coordinates outside the retained variables. -/
noncomputable def deletedDegree (f : σ → τ) : (τ →₀ ℕ) →+ ℚ := by
  classical
  exact gaussCosts (fun j => if j ∈ range f then 0 else 1)

/-- A renamed monomial has no degree in the deleted variables. -/
theorem deletedDegree_mapDomain (m : σ →₀ ℕ) :
    deletedDegree f (m.mapDomain f) = 0 := by
  classical
  rw [deletedDegree, gaussCosts_mapDomain]
  simp [gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum]

/-- A monomial involving a variable outside the retained ones has positive deleted degree. -/
theorem deletedDegree_pos {m : τ →₀ ℕ} (hm : ¬ (↑m.support : Set τ) ⊆ range f) :
    0 < deletedDegree f m := by
  classical
  obtain ⟨i, hi, hif⟩ := not_subset.mp hm
  rw [deletedDegree, gaussCosts, Finsupp.liftAddHom_apply, Finsupp.sum]
  have hn : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  refine (show (0 : ℚ) < m i • (if i ∈ range f then 0 else 1 : ℚ) by
      simp [hif, hn]).trans_le ?_
  change m i • (if i ∈ range f then 0 else 1 : ℚ) ≤
    ∑ j ∈ m.support, m j • (if j ∈ range f then 0 else 1 : ℚ)
  exact Finset.single_le_sum
    (fun j _ => nsmul_nonneg
        (show (0 : ℚ) ≤ (if j ∈ range f then 0 else 1) by split_ifs <;> norm_num) _) hi

variable [Fintype τ] in
/-- Once the weight of the deleted variables increases, the value of
the difference from the specialization grows beyond every finite bound. -/
theorem eventually_weightedGaussFrac_killCompl (ν : AddValuation F (WithTop ℝ))
    (w : (τ →₀ ℕ) →+ ℝ) (s : (τ →₀ ℕ) →+ ℚ)
    (hs : ∀ m : τ →₀ ℕ, ¬ (↑m.support : Set τ) ⊆ range f → 0 < s m)
    (p : P τ) (B : ℝ) :
    ∀ᶠ h : ℝ in atTop, (B : WithTop ℝ) ≤ weightedGaussFrac ν (affineMonomialWeight w s h)
      (algebraMap (P τ) (RF τ) p -
        renameFraction f hf (algebraMap (P σ) (RF σ) (killCompl hf p))) := by
  let err := p - rename f (killCompl hf p)
  have hbound (m : err.support) : ∀ᶠ h : ℝ in atTop, (B : WithTop ℝ) ≤
      weightedTerm ν (affineMonomialWeight w s h) err m.1 := by
    have hpos : 0 < (s m.1 : ℝ) := by exact_mod_cast hs _ (support_killCompl_error f hf p m.2)
    let d := val0 ν (err.coeff m.1) + w m.1
    filter_upwards [eventually_ge_atTop ((B - d) / (s m.1 : ℝ))] with h hh
    rw [weightedTerm_eq_affineGaussTerm ν w s err h m, WithTop.coe_le_coe]
    change B ≤ s m.1 • h + d
    rw [Rat.smul_def]
    have he := (div_le_iff₀ hpos).mp hh
    linarith
  filter_upwards [eventually_all.mpr hbound] with h hh
  rw [renameFraction_algebraMap, ← map_sub, weightedGaussFrac_algebraMap, weightedGauss,
      Finset.le_inf_iff]
  exact fun m hm => hh ⟨m, hm⟩

end Counting.GaussSeries
