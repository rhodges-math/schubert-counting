module

public import SchubertCounting.SkewFields.TightValue

/-! # Losses and tight edges

Let `R` be a linear representation on states `σ` with a potential `P : σ → ℤ` (for a full
canonical representation, `P i = ρ(pᵢ)`). The *loss* of a transition `i → j` with label `ℓ` is
`P i + ρ(ℓ) - P j` (`SkewFields.loss`); the state order makes the losses of nonzero
transitions nonnegative (`SkewFields.LossNonneg`). The sum of the losses along a walk from `i`
to `j` spelling `w` is `ρ(w) - (P j - P i)` (`SkewFields.LossNonneg.walk`).

Edges of zero loss are *tight*. `SkewFields.tightRep` keeps the tight entries `M⁰_ℓ` and
`SkewFields.looseRep` the others, so that `∑ M_ℓ [ℓ] = ∑ M⁰_ℓ [ℓ] + ∑ (M_ℓ - M⁰_ℓ) [ℓ]`
(`SkewFields.letterMat_tight_add_loose`). Walks of tight edges from `i` to `j` have value exactly
`P j - P i` (`SkewFields.rho_of_tight_walk`); the tight representation inherits positive cycles
and the relation `M_ℓ M_{ℓ⁻¹} = 0`.

For a representation with positive cycles and `M_ℓ M_{ℓ⁻¹} = 0`, the path sums
`Z = SkewFields.LinRep.stackSeries` have the coefficient `(M_w)ᵢⱼ` at each reduced word `w`
(`SkewFields.coeff_stackSeries_of_mm`). Hence the entry `Zᵢⱼ` lies above `P j - P i`
(`SkewFields.isAbove_stackSeries`), and for the tight representation it is homogeneous of value
`P j - P i` (`SkewFields.isHomog_tight_stackSeries`).
-/

@[expose] public section

namespace SkewFields

open Matrix LinRep

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι]
  {a : ι → ℤ} {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- The empty word has primary value zero. -/
theorem rho_mk_nil : rho a (FreeGroup.mk ([] : List (ι × Bool))) = 0 := by
  rw [← FreeGroup.one_eq_mk]; simp [rho]

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- The primary value of `ℓ w` is `ρ(ℓ) + ρ(w)`. -/
theorem rho_mk_cons (ℓ : ι × Bool) (w : List (ι × Bool)) :
    rho a (FreeGroup.mk (ℓ :: w)) = rho a (FreeGroup.mk [ℓ]) + rho a (FreeGroup.mk w) := by
  rw [← rho_mul, FreeGroup.mul_mk]; rfl

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] in
/-- `ρ(ℓ⁻¹) = -ρ(ℓ)`. -/
theorem rho_letterInv (ℓ : ι × Bool) :
    rho a (FreeGroup.mk [letterInv ℓ]) = -rho a (FreeGroup.mk [ℓ]) := by
  rw [mk_letterInv]
  have := rho_mul a (FreeGroup.mk [ℓ])⁻¹ (FreeGroup.mk [ℓ])
  rw [inv_mul_cancel, FreeGroup.one_eq_mk, rho_mk_nil] at this
  omega

variable (a) in
/-- The loss `P i + ρ(ℓ) - P j` of a transition `i → j` with label `ℓ`. -/
def loss (P : σ → ℤ) (i : σ) (ℓ : ι × Bool) (j : σ) : ℤ := P i + rho a (FreeGroup.mk [ℓ]) - P j

variable (a) in
/-- The nonzero transitions of `R` have nonnegative loss for the potential `P`. -/
def LossNonneg (R : LinRep k (ι × Bool) σ) (P : σ → ℤ) : Prop :=
  ∀ ℓ i j, R.trans ℓ i j ≠ 0 → 0 ≤ loss a P i ℓ j

variable (a) in
/-- The tight part of `R`: the entries `M⁰_ℓ` of `M_ℓ` on transitions of zero loss. -/
def tightRep (R : LinRep k (ι × Bool) σ) (P : σ → ℤ) : LinRep k (ι × Bool) σ :=
  ⟨R.start, fun ℓ => Matrix.of fun i j => if loss a P i ℓ j = 0 then R.trans ℓ i j else 0, R.term⟩

variable (a) in
/-- The loose part of `R`: the entries of `M_ℓ` on transitions of nonzero loss. -/
def looseRep (R : LinRep k (ι × Bool) σ) (P : σ → ℤ) : LinRep k (ι × Bool) σ :=
  ⟨R.start, fun ℓ => Matrix.of fun i j => if loss a P i ℓ j = 0 then 0 else R.trans ℓ i j, R.term⟩

omit [WellFoundedLT ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- `∑ M_ℓ [ℓ] = ∑ M⁰_ℓ [ℓ] + ∑ (M_ℓ - M⁰_ℓ) [ℓ]`. -/
theorem letterMat_tight_add_loose (R : LinRep k (ι × Bool) σ) (P : σ → ℤ) :
    R.letterMat a = (tightRep a R P).letterMat a + (looseRep a R P).letterMat a := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply]
  simp only [letterMat, ← Finset.sum_add_distrib, ← mul_add, ← map_add]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 2
  simp only [tightRep, looseRep, of_apply]
  split_ifs <;> simp

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- The losses along a walk from `i` to `j` spelling `w` sum to `ρ(w) - (P j - P i)`. -/
theorem LossNonneg.walk {R : LinRep k (ι × Bool) σ} {P : σ → ℤ} (h : LossNonneg a R P)
    {i j : σ} {w : List (ι × Bool)} (hw : LWalk R.Edge i w j) :
    P j - P i ≤ rho a (FreeGroup.mk w) := by
  induction hw with
  | nil v => rw [rho_mk_nil]; omega
  | @cons u v w ℓ s he _ ih =>
    have := h ℓ u v he
    rw [rho_mk_cons]
    unfold loss at this
    omega

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- Walks of tight edges from `i` to `j` have value `P j - P i`. -/
theorem rho_of_tight_walk {R : LinRep k (ι × Bool) σ} {P : σ → ℤ} {i j : σ}
    {w : List (ι × Bool)} (hw : LWalk (tightRep a R P).Edge i w j) :
    rho a (FreeGroup.mk w) = P j - P i := by
  induction hw with
  | nil v => rw [rho_mk_nil]; omega
  | @cons u v w ℓ s he _ ih =>
    have : loss a P u ℓ v = 0 := by
      by_contra h0
      exact he (by simp [tightRep, h0])
    rw [rho_mk_cons]
    unfold loss at this
    omega

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- Every tight edge is an edge of `R`. -/
theorem tightRep_edge {R : LinRep k (ι × Bool) σ} {P : σ → ℤ} {i j : σ} {ℓ : ι × Bool}
    (h : (tightRep a R P).Edge i ℓ j) : R.Edge i ℓ j := fun h0 => h (by simp [tightRep, h0])

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- The tight part inherits positive cycles. -/
theorem positiveCycles_tightRep {R : LinRep k (ι × Bool) σ} (P : σ → ℤ)
    (hc : R.PositiveCycles a) : (tightRep a R P).PositiveCycles a :=
  fun i w hw h => hc i w hw (h.mono fun _ _ _ e => tightRep_edge e)

omit [LinearOrder ι] [WellFoundedLT ι] [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
/-- The tight part inherits `M_ℓ M_{ℓ⁻¹} = 0`. -/
theorem tightRep_mm {R : LinRep k (ι × Bool) σ} {P : σ → ℤ} (hP : LossNonneg a R P)
    (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0) (ℓ : ι × Bool) :
    (tightRep a R P).trans ℓ * (tightRep a R P).trans (letterInv ℓ) = 0 := by
  ext i j
  have hsum := congrFun (congrFun (hMM ℓ) i) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hsum ⊢
  have hinv := rho_letterInv (a := a) ℓ
  by_cases hij : P i = P j
  · rw [← hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [tightRep, of_apply]
    by_cases h1 : R.trans ℓ i x = 0
    · simp [h1]
    by_cases h2 : R.trans (letterInv ℓ) x j = 0
    · simp [h2]
    have l1 := hP _ _ _ h1
    have l2 := hP _ _ _ h2
    unfold loss at l1 l2 ⊢
    rw [hinv] at l2 ⊢
    have e1 : P i + rho a (FreeGroup.mk [ℓ]) - P x = 0 := by omega
    have e2 : P x + -rho a (FreeGroup.mk [ℓ]) - P j = 0 := by omega
    rw [ite_eq_left e1, ite_eq_left e2]
  · refine Finset.sum_eq_zero fun x _ => ?_
    simp only [tightRep, of_apply]
    unfold loss
    rw [hinv]
    split_ifs <;> first | (exfalso; omega) | simp

/-- With `M_ℓ M_{ℓ⁻¹} = 0`, the path sums have coefficient `(M_w)ᵢⱼ` at each reduced word `w`. -/
theorem coeff_stackSeries_of_mm (R : LinRep k (ι × Bool) σ) (hc : R.PositiveCycles a)
    (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0) (i j : σ) (g : CostGroup ι a) :
    (R.stackSeries hc i j).coeff g = R.mat ((costProj a).π g).toWord i j := by
  rw [coeff_stackSeries, R.stackMat_eq_one hMM]
  simp [stackProd, mat]

/-- The path sums `Zᵢⱼ` lie above `P j - P i`. -/
theorem isAbove_stackSeries {R : LinRep k (ι × Bool) σ} {P : σ → ℤ} (hP : LossNonneg a R P)
    (hc : R.PositiveCycles a) (hMM : ∀ ℓ, R.trans ℓ * R.trans (letterInv ℓ) = 0) (i j : σ) :
    IsAbove (P j - P i) (R.stackSeries hc i j) := fun g hg => by
  rw [coeff_stackSeries_of_mm R hc hMM] at hg
  have := hP.walk (R.walk_of_mat_ne_zero hg)
  rwa [FreeGroup.mk_toWord] at this

/-- The tight path sums `Tᵢⱼ` are homogeneous of value `P j - P i`. -/
theorem isHomog_tight_stackSeries {R : LinRep k (ι × Bool) σ} {P : σ → ℤ}
    (hc : (tightRep a R P).PositiveCycles a)
    (hMM : ∀ ℓ, (tightRep a R P).trans ℓ * (tightRep a R P).trans (letterInv ℓ) = 0) (i j : σ) :
    IsHomog (P j - P i) ((tightRep a R P).stackSeries hc i j) := fun g hg => by
  rw [coeff_stackSeries_of_mm _ hc hMM] at hg
  have := rho_of_tight_walk ((tightRep a R P).walk_of_mat_ne_zero hg)
  rwa [FreeGroup.mk_toWord] at this

end SkewFields
