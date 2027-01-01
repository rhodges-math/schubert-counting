module

public import SchubertCounting.Paper.CountingPerturbEquivariantConj
public import SchubertCounting.Paper.CountingPerturbGaussFrac
public import Mathlib.Analysis.Complex.Basic

/-! # Reduction of integral polynomials to residue polynomials over `ℂ`

The setting for equivariant rational matrices: a field `K` containing `ℂ`, with an additive
valuation `v` that vanishes on `ℂ^×` and has residue field `ℂ` (`Counting.ComplexResidue`). This
holds for the field generated over `ℂ` by the rational powers of the central monomials, and for
`𝔽`.

The integral elements form a subring (`Counting.valInt`) with a residue map to `ℂ`
(`Counting.ComplexResidue.residue`), whose kernel is the elements of positive value. Polynomials
with integral coefficients reduce coefficientwise; the Gauss value of an integral polynomial is
positive exactly when its reduction vanishes (`Counting.ComplexResidue.gaussFun_pos_iff`).
Simultaneous conjugation by a constant matrix commutes with every change of coefficients
(`Counting.map_conjPoly`).
-/

@[expose] public section

namespace Counting

open MvPolynomial LinearOrderedAddCommGroupWithTop

noncomputable section

section Conj

variable {R S : Type*} [CommRing R] [CommRing S] {J ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Simultaneous conjugation commutes with a change of coefficients. -/
theorem map_conjPoly (f : R →+* S) (u : (Matrix ι ι R)ˣ) (P : MvPolynomial (J × ι × ι) R) :
    map f (conjPoly u P) = conjPoly (Units.map f.mapMatrix.toMonoidHom u) (map f P) := by
  have h : (map f).comp (conjPoly (J := J) u).toRingHom =
      (conjPoly (Units.map f.mapMatrix.toMonoidHom u)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro ⟨j, i, l⟩
      simp [conjPoly_X, Units.coe_map_inv]
  exact RingHom.congr_fun h P

end Conj

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]

variable (v : AddValuation K Γ₀) in
/-- The ring `{x : 0 ≤ v x}` of integral elements. -/
def valInt : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {x y} hx hy := show 0 ≤ v (x * y) by
    rw [AddValuation.map_mul]; exact add_nonneg hx hy
  one_mem' := by simp
  add_mem' {x y} hx hy := le_trans (le_min hx hy) (v.map_add x y)
  zero_mem' := by simp
  neg_mem' {x} hx := show 0 ≤ v (-x) by rw [AddValuation.map_neg]; exact hx

section Lift

variable {v : AddValuation K Γ₀} {σ : Type*}

/-- An integral polynomial is the image of a polynomial over the integral elements. -/
theorem valInt_exists_map_eq {P : MvPolynomial σ K} (hP : ∀ m, 0 ≤ v (P.coeff m)) :
    ∃ Q : MvPolynomial σ (valInt v), map (valInt v).subtype Q = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial]
  rfl

/-- The Gauss value of a polynomial with integral coefficients is nonnegative. -/
theorem gaussFun_map_nonneg (Q : MvPolynomial σ (valInt v)) :
    0 ≤ gaussFun v (map (valInt v).subtype Q) := by
  rw [le_gaussFun_iff]
  intro m
  rw [coeff_map]
  exact (Q.coeff m).2

end Lift

variable [Algebra ℂ K]

/-- The residue field of `v` is `ℂ`: nonzero complex constants have value zero, and every
integral element is a complex constant up to an element of positive value. -/
structure ComplexResidue (v : AddValuation K Γ₀) : Prop where
  val_const : ∀ c : ℂ, c ≠ 0 → v (algebraMap ℂ K c) = 0
  exists_const : ∀ x : K, 0 ≤ v x → ∃ c : ℂ, 0 < v (x - algebraMap ℂ K c)

namespace ComplexResidue

variable {v : AddValuation K Γ₀} (hv : ComplexResidue v)
include hv

/-- Complex constants are integral. -/
theorem val_const_nonneg (c : ℂ) : 0 ≤ v (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [hv.val_const c hc]

/-- The complex constant of an integral element is unique. -/
theorem const_unique {x : K} {c c' : ℂ} (h : 0 < v (x - algebraMap ℂ K c))
    (h' : 0 < v (x - algebraMap ℂ K c')) : c = c' := by
  by_contra hne
  have h1 : v (algebraMap ℂ K (c' - c)) = 0 := hv.val_const _ (sub_ne_zero.mpr (Ne.symm hne))
  have h2 : algebraMap ℂ K (c' - c) = (x - algebraMap ℂ K c) - (x - algebraMap ℂ K c') := by
    rw [map_sub]; ring
  have h3 := v.map_sub (x - algebraMap ℂ K c) (x - algebraMap ℂ K c')
  rw [← h2, h1] at h3
  exact lt_irrefl _ (lt_of_lt_of_le (lt_min h h') h3)

/-- The residue map from integral elements to `ℂ`. -/
def residue : valInt v →+* ℂ where
  toFun x := Classical.choose (hv.exists_const x x.2)
  map_one' := hv.const_unique (Classical.choose_spec (hv.exists_const _ (valInt v).one_mem))
    (by simp)
  map_mul' x y := by
    refine hv.const_unique (Classical.choose_spec (hv.exists_const _ (x * y).2)) ?_
    set a := Classical.choose (hv.exists_const x x.2)
    set b := Classical.choose (hv.exists_const y y.2)
    have ha : 0 < v (x - algebraMap ℂ K a) := Classical.choose_spec (hv.exists_const x x.2)
    have hb : 0 < v (y - algebraMap ℂ K b) := Classical.choose_spec (hv.exists_const y y.2)
    have e : ((x * y : valInt v) : K) - algebraMap ℂ K (a * b) =
        (x : K) * (y - algebraMap ℂ K b) + algebraMap ℂ K b * (x - algebraMap ℂ K a) := by
      rw [Subring.coe_mul, map_mul]; ring
    rw [e]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
    · rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hb (le_add_of_nonneg_left x.2)
    · rw [AddValuation.map_mul]
      exact lt_of_lt_of_le ha (le_add_of_nonneg_left (hv.val_const_nonneg b))
  map_zero' := hv.const_unique (Classical.choose_spec (hv.exists_const _ (valInt v).zero_mem))
    (by simp)
  map_add' x y := by
    refine hv.const_unique (Classical.choose_spec (hv.exists_const _ (x + y).2)) ?_
    have ha := Classical.choose_spec (hv.exists_const x x.2)
    have hb := Classical.choose_spec (hv.exists_const y y.2)
    have e : ((x + y : valInt v) : K) - algebraMap ℂ K (Classical.choose (hv.exists_const x x.2)
        + Classical.choose (hv.exists_const y y.2)) =
        (x - algebraMap ℂ K (Classical.choose (hv.exists_const x x.2))) +
        (y - algebraMap ℂ K (Classical.choose (hv.exists_const y y.2))) := by
      rw [Subring.coe_add, map_add]; ring
    rw [e]
    exact lt_of_lt_of_le (lt_min ha hb) (v.map_add _ _)

/-- The defining property of the residue. -/
theorem residue_spec (x : valInt v) : 0 < v (x - algebraMap ℂ K (hv.residue x)) :=
  Classical.choose_spec (hv.exists_const x x.2)

/-- The residue is characterized by its defining property. -/
theorem residue_eq_iff (x : valInt v) (c : ℂ) :
    hv.residue x = c ↔ 0 < v (x - algebraMap ℂ K c) :=
  ⟨fun h => h ▸ hv.residue_spec x, fun h => hv.const_unique (hv.residue_spec x) h⟩

/-- The kernel of the residue map is the elements of positive value. -/
theorem residue_eq_zero_iff (x : valInt v) : hv.residue x = 0 ↔ 0 < v (x : K) := by
  rw [residue_eq_iff, map_zero, sub_zero]

/-- The complex constants as integral elements. -/
def constInt : ℂ →+* valInt v :=
  (algebraMap ℂ K).codRestrict (valInt v) hv.val_const_nonneg

/-- The residue of a complex constant is itself. -/
theorem residue_constInt (c : ℂ) : hv.residue (hv.constInt c) = c := by
  rw [residue_eq_iff]
  show 0 < v (algebraMap ℂ K c - algebraMap ℂ K c)
  rw [sub_self, AddValuation.map_zero]
  exact top_pos

variable {σ : Type*}

/-- The Gauss value of an integral polynomial is positive exactly when its residue polynomial
vanishes. -/
theorem gaussFun_pos_iff (Q : MvPolynomial σ (valInt v)) :
    0 < gaussFun v (map (valInt v).subtype Q) ↔ map hv.residue Q = 0 := by
  constructor
  · intro h
    ext m
    have h1 : hv.residue (Q.coeff m) = 0 := by
      rw [residue_eq_zero_iff]
      have := lt_of_lt_of_le h (gaussFun_le_coeff _ m)
      rwa [coeff_map] at this
    simpa [coeff_map] using h1
  · intro h
    by_cases hQ : map (valInt v).subtype Q = 0
    · rw [hQ, gaussFun_zero]
      exact top_pos
    obtain ⟨m, hm, hmv⟩ := exists_coeff_eq_gaussFun (v := v) hQ
    rw [← hmv, coeff_map]
    have h1 := congrArg (fun P => P.coeff m) h
    simp only [coeff_map] at h1
    have h2 : hv.residue (Q.coeff m) = 0 := by simpa using h1
    exact (hv.residue_eq_zero_iff (Q.coeff m)).mp h2

end ComplexResidue

end

end Counting
