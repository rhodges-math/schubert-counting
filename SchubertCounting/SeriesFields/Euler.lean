module

public import SchubertCounting.SeriesFields.TowerIntegers
public import SchubertCounting.SeriesFields.HahnTwist
public import Mathlib.Algebra.Order.Group.PiLex
public import TauCeti.RingTheory.Derivation.DualNumber
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nakayama
public import TauCeti.Algebra.Lie.AdjointAction.Basic
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.Pair

/-!
# The Euler derivations of `𝔽`

The Euler derivation `∂ᵢ = sᵢ ∂/∂sᵢ` of `IterPuiseux n`. For the outer
variable it multiplies the coefficient of `s^q` by `q`; for an inner variable it applies the Euler
derivation of `IterPuiseux n` to each coefficient. Both are `ℂ`-derivations.
-/

@[expose] public section

namespace SeriesFields

namespace IterPuiseux

open HahnSeries

variable (n : ℕ)

/-- The coefficientwise operator on `IterPuiseux (n + 1)` given by a family `φ q`. -/
noncomputable def stepOp (φ : ℚ → IterPuiseux n →+ IterPuiseux n) (f : IterPuiseux (n + 1)) :
    IterPuiseux (n + 1) :=
  ofHahn n (twist φ (toHahn n f))
    (mem_puiseux_of_support_subset _ (toHahn_mem_puiseux n f) (support_twist_subset φ _))

/-- Under `toHahn`, a coefficientwise operator acts on the coefficients. -/
theorem toHahn_stepOp (φ : ℚ → IterPuiseux n →+ IterPuiseux n) (f : IterPuiseux (n + 1)) :
    toHahn n (stepOp n φ f) = twist φ (toHahn n f) := rfl

/-- A coefficientwise operator satisfying the Leibniz rule and killing the constants of `ℂ` is
a `ℂ`-derivation. -/
noncomputable def stepDeriv (φ : ℚ → IterPuiseux n →+ IterPuiseux n)
    (hφ : ∀ i j a b, φ (i + j) (a * b) = φ i a * b + a * φ j b)
    (h0 : ∀ z : ℂ, φ 0 (algebraMap ℂ (IterPuiseux n) z) = 0) :
    Derivation ℂ (IterPuiseux (n + 1)) (IterPuiseux (n + 1)) :=
  Derivation.mk'
    { toFun := stepOp n φ
      map_add' := fun f g => toHahn_injective n (by
        rw [toHahn_stepOp, map_add, map_add, twist_add, toHahn_stepOp, toHahn_stepOp])
      map_smul' := fun z f => toHahn_injective n (by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, toHahn_stepOp, map_mul,
          map_mul, algebraMap_succ, twist_mul φ hφ, twist_single, h0, single_eq_zero, zero_mul,
          zero_add, toHahn_stepOp]) }
    fun f g => toHahn_injective n (by
      change toHahn n (stepOp n φ (f * g)) = toHahn n (f * stepOp n φ g + g * stepOp n φ f)
      rw [toHahn_stepOp, map_mul, twist_mul φ hφ, map_add, map_mul, map_mul, toHahn_stepOp,
        toHahn_stepOp]
      ring)

/-- The family for the outer variable: multiplication by the exponent. -/
noncomputable def outerFamily : ℚ → IterPuiseux n →+ IterPuiseux n :=
  fun q => AddMonoidHom.mulLeft (q : IterPuiseux n)

/-- The Euler derivation of the outer variable. -/
noncomputable def outerEuler : Derivation ℂ (IterPuiseux (n + 1)) (IterPuiseux (n + 1)) :=
  stepDeriv n (outerFamily n)
    (fun i j a b => by simp only [outerFamily, AddMonoidHom.coe_mulLeft]; push_cast; ring)
    (fun z => by simp [outerFamily])

/-- The Euler derivation of an inner variable, from a derivation of the coefficients. -/
noncomputable def innerEuler (D : Derivation ℂ (IterPuiseux n) (IterPuiseux n)) :
    Derivation ℂ (IterPuiseux (n + 1)) (IterPuiseux (n + 1)) :=
  stepDeriv n (fun _ => D.toLinearMap.toAddMonoidHom)
    (fun i j a b => by
      simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz,
        smul_eq_mul]
      ring)
    (fun z => D.map_algebraMap z)

/-- **The Euler derivations** `∂ᵢ = sᵢ ∂/∂sᵢ` of `IterPuiseux n`. -/
noncomputable def euler : (n : ℕ) → Fin n → Derivation ℂ (IterPuiseux n) (IterPuiseux n)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (outerEuler n) (fun j => innerEuler n (euler n j)) i

/-- The outer Euler derivation multiplies the coefficient of `s^q` by `q`. -/
theorem toHahn_euler_zero (f : IterPuiseux (n + 1)) :
    toHahn n (euler (n + 1) 0 f) = twist (outerFamily n) (toHahn n f) := rfl

/-- An inner Euler derivation acts on each coefficient. -/
theorem toHahn_euler_succ (j : Fin n) (f : IterPuiseux (n + 1)) :
    toHahn n (euler (n + 1) j.succ f) =
      twist (fun _ => (euler n j).toLinearMap.toAddMonoidHom) (toHahn n f) := rfl

private theorem coeff_ratCast_mul {K : Type*} [Field K] (q : ℚ) (x : HahnSeries ℚ K) (r : ℚ) :
    ((q : HahnSeries ℚ K) * x).coeff r = (q : K) * x.coeff r := by
  rw [← map_ratCast (C : K →+* HahnSeries ℚ K), C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]

/-- The difference `∂ᵢ f − (ν f)ᵢ f`, whose value exceeds that of `f`. -/
noncomputable def eulerDefect (n : ℕ) (i : Fin n) (f : IterPuiseux n) : IterPuiseux n :=
  euler n i f - ((valVec n f i : ℚ) : IterPuiseux n) * f

private theorem toHahn_eulerDefect (i : Fin (n + 1)) (f : IterPuiseux (n + 1)) :
    toHahn n (eulerDefect (n + 1) i f) =
      toHahn n (euler (n + 1) i f) - ((valVec (n + 1) f i : ℚ) : HahnSeries ℚ _) * toHahn n f := by
  rw [eulerDefect, map_sub, map_mul, map_ratCast]

/-- A series all of whose coefficients up to the order of `x ≠ 0` vanish is zero or has larger
order. -/
private theorem order_lt_of_coeff {K : Type*} [Field K] {x y : HahnSeries ℚ K} (hy : y ≠ 0)
    (h : ∀ r ≤ x.order, y.coeff r = 0) : x.order < y.order := by
  by_contra hle
  exact hy (coeff_order_eq_zero.1 (h _ (not_lt.1 hle)))

/-- **The first term of the Euler derivative**: for `f ≠ 0`, the value
of `∂ᵢ f − (ν f)ᵢ f` is strictly larger than that of `f`. For the outer variable this is the first
term of the Laurent series; for an inner variable it follows by induction from the coefficients. -/
theorem eulerDefect_lt : ∀ (n : ℕ) (i : Fin n) (f : IterPuiseux n), f ≠ 0 →
    eulerDefect n i f = 0 ∨ toLex (valVec n f) < toLex (valVec n (eulerDefect n i f))
  | 0, i, _, _ => i.elim0
  | n + 1, i, f, hf => by
    set x := toHahn n f
    have hx : x ≠ 0 := (toHahn_eq_zero_iff n f).not.2 hf
    by_cases hE : eulerDefect (n + 1) i f = 0
    · exact Or.inl hE
    right
    set y := toHahn n (eulerDefect (n + 1) i f) with hy_def
    have hy : y ≠ 0 := (toHahn_eq_zero_iff n _).not.2 hE
    have hlow : ∀ r < x.order, y.coeff r = 0 := by
      intro r hr
      have hxr : x.coeff r = 0 := coeff_eq_zero_of_lt_order hr
      rw [hy_def, toHahn_eulerDefect, coeff_sub, coeff_ratCast_mul, hxr, mul_zero, sub_zero]
      cases i using Fin.cases with
      | zero => rw [toHahn_euler_zero, coeff_twist, hxr, map_zero]
      | succ j => rw [toHahn_euler_succ, coeff_twist, hxr, map_zero]
    rw [valVec_succ, valVec_succ]
    cases i using Fin.cases with
    | zero =>
      refine (lex_cons_lt_iff _ _ _ _).2 (Or.inl (order_lt_of_coeff hy fun r hr => ?_))
      rcases hr.lt_or_eq with hr | rfl
      · exact hlow r hr
      · rw [toHahn_eulerDefect, coeff_sub, coeff_ratCast_mul, toHahn_euler_zero,
          coeff_twist,
          valVec_succ, Fin.cons_zero]
        simp only [outerFamily, AddMonoidHom.coe_mulLeft, sub_self]
    | succ j =>
      have hlc : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hx
      have hcoeff : y.coeff x.order = eulerDefect n j x.leadingCoeff := by
        rw [hy_def, toHahn_eulerDefect, coeff_sub, coeff_ratCast_mul, toHahn_euler_succ,
          coeff_twist,
          valVec_succ, Fin.cons_succ, eulerDefect, ← leadingCoeff_eq]
        rfl
      rcases eulerDefect_lt n j x.leadingCoeff hlc with h0 | hlt
      · refine (lex_cons_lt_iff _ _ _ _).2 (Or.inl (order_lt_of_coeff hy fun r hr => ?_))
        rcases hr.lt_or_eq with hr | rfl
        · exact hlow r hr
        · rw [hcoeff, h0]
      · have hge : x.order ≤ y.order := by
          by_contra hlt'
          exact hy (coeff_order_eq_zero.1 (hlow _ (not_le.1 hlt')))
        rcases hge.lt_or_eq with hgt | heq
        · exact (lex_cons_lt_iff _ _ _ _).2 (Or.inl hgt)
        · refine (lex_cons_lt_iff _ _ _ _).2 (Or.inr ⟨heq, ?_⟩)
          rw [leadingCoeff_eq (x := y), ← heq, hcoeff]
          exact hlt

/-- An element of positive value lies in the valuation ring. -/
private theorem pos_mem (n : ℕ) {g : IterPuiseux n} (hg : 0 < val n g) : g ∈ integers n :=
  (mem_integers_iff n g).2 hg.le

/-- The quotient `(∂ᵢ f − (ν f)ᵢ f) / f` has positive value or vanishes. -/
private theorem defect_div (n : ℕ) (i : Fin n) {f : IterPuiseux n} (hf : f ≠ 0) :
    eulerDefect n i f / f = 0 ∨ 0 < val n (eulerDefect n i f / f) := by
  rcases eulerDefect_lt n i f hf with h | h
  · left; rw [h, zero_div]
  · by_cases hg : eulerDefect n i f = 0
    · left; rw [hg, zero_div]
    right
    have hq : eulerDefect n i f / f ≠ 0 := div_ne_zero hg hf
    rw [val_of_ne_zero n hq, div_eq_mul_inv, valVec_mul n hg (inv_ne_zero hf), valVec_inv n hf,
      ← sub_eq_add_neg, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact sub_pos.2 h

private theorem euler_div_eq (n : ℕ) (i : Fin n) {f : IterPuiseux n} (hf : f ≠ 0) :
    euler n i f / f =
      algebraMap ℂ (IterPuiseux n) (valVec n f i : ℂ) + eulerDefect n i f / f := by
  rw [eulerDefect, sub_div, mul_div_assoc, div_self hf, mul_one, map_ratCast, add_sub_cancel]

/-- **Euler quotients are integral**: for `f ≠ 0`, `(∂ᵢ f) / f` lies in
the valuation ring. -/
theorem euler_div_mem_integers (n : ℕ) (i : Fin n) {f : IterPuiseux n} (hf : f ≠ 0) :
    euler n i f / f ∈ integers n := by
  rw [euler_div_eq n i hf]
  refine add_mem (algebraMap_mem_integers n _) ?_
  rcases defect_div n i hf with h | h
  · rw [h]; exact zero_mem _
  · exact pos_mem n h

/-- **The residue of an Euler quotient**: for `f ≠ 0`, the residue of
`(∂ᵢ f) / f` is the `i`-th coordinate `(ν f)ᵢ` of the value of `f`. -/
theorem residue_euler_div (n : ℕ) (i : Fin n) {f : IterPuiseux n} (hf : f ≠ 0) :
    residue n ⟨euler n i f / f, euler_div_mem_integers n i hf⟩ = (valVec n f i : ℂ) := by
  have hd : eulerDefect n i f / f ∈ integers n := by
    rcases defect_div n i hf with h | h
    · rw [h]; exact zero_mem _
    · exact pos_mem n h
  have hsplit : (⟨euler n i f / f, euler_div_mem_integers n i hf⟩ : integers n) =
      ⟨algebraMap ℂ (IterPuiseux n) (valVec n f i : ℂ), algebraMap_mem_integers n _⟩ +
        ⟨eulerDefect n i f / f, hd⟩ := Subtype.ext (euler_div_eq n i hf)
  rw [hsplit, map_add, residue_algebraMap, add_eq_left]
  by_contra hne
  rcases defect_div n i hf with h | h
  · exact hne (by rw [show (⟨_, hd⟩ : integers n) = 0 from Subtype.ext h, map_zero])
  · have := val_eq_zero_of_residue_ne_zero n ⟨_, hd⟩ hne
    exact h.ne' this

/-- **The first-order Euler deformation**: the ring homomorphism
`f ↦ f + ε ∂ᵢ f` from `IterPuiseux n` into the dual numbers `𝔽[ε]/(ε²)`, fixing `ℂ`. -/
noncomputable def eulerDual (n : ℕ) (i : Fin n) :
    IterPuiseux n →ₐ[ℂ] DualNumber (IterPuiseux n) :=
  (TauCeti.derivationToTrivSqZeroExtEquivLift ℂ (IterPuiseux n) (IterPuiseux n) (euler n i)).1

/-- The constant part of `f + ε ∂ᵢ f` is `f`. -/
theorem fst_eulerDual (n : ℕ) (i : Fin n) (f : IterPuiseux n) :
    TrivSqZeroExt.fst (eulerDual n i f) = f := by
  rw [eulerDual, TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The `ε`-part of `f + ε ∂ᵢ f` is `∂ᵢ f`. -/
theorem snd_eulerDual (n : ℕ) (i : Fin n) (f : IterPuiseux n) :
    TrivSqZeroExt.snd (eulerDual n i f) = euler n i f := by
  rw [eulerDual, TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd]

end IterPuiseux

end SeriesFields
