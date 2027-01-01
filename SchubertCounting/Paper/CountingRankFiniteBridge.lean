module

public import SchubertCounting.Paper.CountingRankFiniteDom
public import Mathlib.RingTheory.LaurentSeries

/-!
# Series with matrix coefficients as matrices of Laurent series (for evaluation at generic matrices)

Evaluating the coefficients of a series in `𝔻((π))` at `ℓ × ℓ` matrices over `K` gives a series
with matrix coefficients; read entrywise, it is an `ℓ × ℓ` matrix over `K((π))`. The map
`Counting.lauMat : Mat_ℓ(K)((π)) → Mat_ℓ(K((π)))` is a ring homomorphism (the product
coefficient `∑_{u + v = j}` is the same on both sides, `Counting.hahn_coeff_mul`).

`Counting.evalSer k W` composes it with the coefficientwise evaluation at `W_i` on the series
whose coefficients lie in the domain `domSub k W`: this is the substitution `U_i ↦ W_i` in a
computation of `𝔻((π))` whose coefficient calculations are all defined at the `W_i`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Hahn

variable {R : Type*} [Ring R]

/-- The product coefficient of Laurent series as a finite sum over the first exponent. -/
theorem hahn_coeff_mul (x y : HahnSeries ℤ R) (a : ℤ) :
    (x * y).coeff a = ∑ᶠ u, x.coeff u * y.coeff (a - u) := by
  classical
  rw [HahnSeries.coeff_mul]
  symm
  rw [finsum_eq_sum_of_support_subset (s := (Finset.antidiagonal x.isPWO_support
    y.isPWO_support a).image Prod.fst)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨-, -, hpa⟩ := Finset.mem_antidiagonal.mp hp
      rw [← hpa, add_sub_cancel_left]
    · intro p hp q hq hpq
      obtain ⟨-, -, hpa⟩ := Finset.mem_antidiagonal.mp hp
      obtain ⟨-, -, hqa⟩ := Finset.mem_antidiagonal.mp hq
      have h1 : p.1 = q.1 := hpq
      exact Prod.ext h1 (by omega)
  · intro u hu
    rw [Function.mem_support] at hu
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨(u, a - u), Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hu,
      right_ne_zero_of_mul hu, by omega⟩, rfl⟩

end Hahn

section Bridge

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The `(p, q)` entry of a series with matrix coefficients, a Laurent series. -/
def lauEntry (f : MNSeries (Multiplicative ℤ) (Matrix n n K)) (p q : n) : LaurentSeries K :=
  ⟨fun j => f.coeff (Multiplicative.ofAdd j) p q,
    ((f.isPWO_support.image_of_monotone fun _ _ h => Multiplicative.toAdd_le.mpr h).mono
      fun j hj => ⟨Multiplicative.ofAdd j, fun h0 => hj (by simp [h0]), rfl⟩)⟩

omit [Fintype n] [DecidableEq n] in
/-- The coefficients of an entry series. -/
@[simp] theorem lauEntry_coeff (f : MNSeries (Multiplicative ℤ) (Matrix n n K)) (p q : n) (j : ℤ) :
    (lauEntry f p q).coeff j = f.coeff (Multiplicative.ofAdd j) p q := rfl

/-- **Series with matrix coefficients as matrices of Laurent series**, a ring homomorphism. -/
noncomputable def lauMat :
    MNSeries (Multiplicative ℤ) (Matrix n n K) →+* Matrix n n (LaurentSeries K) where
  toFun f := Matrix.of (lauEntry f)
  map_one' := by
    ext p q j
    simp only [Matrix.of_apply, lauEntry_coeff, MNSeries.coeff_one, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      by_cases hj : j = 0
      · subst hj
        simp
      · simp [hj, HahnSeries.coeff_one]
    · by_cases hj : j = 0
      · subst hj
        simp [hpq]
      · simp [hpq, hj]
  map_zero' := by
    ext p q j
    simp
  map_add' f g := by
    ext p q j
    simp [MNSeries.coeff_add]
  map_mul' f g := by
    ext p q j
    simp only [Matrix.of_apply, lauEntry_coeff, MNSeries.coeff_mul, Matrix.mul_apply,
      HahnSeries.coeff_sum, hahn_coeff_mul]
    have h := (Matrix.entryAddMonoidHom K p q).map_finsum
      (MNSeries.finite_mulTerms f g (Multiplicative.ofAdd j))
    simp only [Matrix.entryAddMonoidHom_apply] at h
    rw [h]
    simp only [Matrix.mul_apply]
    rw [finsum_sum_comm]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← finsum_comp_equiv (Multiplicative.ofAdd (α := ℤ))
        (f := fun x => f.coeff x p m * g.coeff (x⁻¹ * Multiplicative.ofAdd j) m q)]
      refine finsum_congr fun u => ?_
      have e : ((Multiplicative.ofAdd u)⁻¹ * Multiplicative.ofAdd j : Multiplicative ℤ) =
          Multiplicative.ofAdd (j - u) := by
        rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
      simp only [e]
    · intro m _
      refine (finite_factorizations f.isPWO_support g.isPWO_support
        (Multiplicative.ofAdd j)).subset fun x hx => ?_
      rw [Function.mem_support] at hx
      refine ⟨fun h0 => hx ?_, fun h0 => hx ?_⟩
      · simp [show f.coeff x = 0 from h0]
      · simp [show g.coeff (x⁻¹ * Multiplicative.ofAdd j) = 0 from h0]

/-- The coefficients of the entries of `lauMat f`. -/
@[simp] theorem lauMat_apply_coeff (f : MNSeries (Multiplicative ℤ) (Matrix n n K)) (p q : n)
    (j : ℤ) : (lauMat f p q).coeff j = f.coeff (Multiplicative.ofAdd j) p q := rfl

end Bridge

section Eval

variable (k : Type) [Field k] {r : ℕ} {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
  (W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K)

/-- **The substitution `U_i ↦ W_i` in `𝔻((π))`**, on the series whose coefficients lie in the
domain of the evaluation at `W`. -/
noncomputable def evalSer :
    serSub (G := Multiplicative ℤ) (domSub k W) →+* Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries K) :=
  lauMat.comp (serHom (domSub k W) (domHom k W))

variable {k W}

/-- The coefficients of an evaluated series are the evaluated coefficients. -/
theorem evalSer_coeff (x : serSub (G := Multiplicative ℤ) (domSub k W)) (p q : Fin ℓ) (j : ℤ) :
    (evalSer k W x p q).coeff j =
      domHom k W ⟨(x : Laur (SkewD k r)).coeff (Multiplicative.ofAdd j),
        mem_serSub_iff.mp x.2 _⟩ p q := by
  simp only [evalSer, RingHom.comp_apply, lauMat_apply_coeff, coeff_serHom]

end Eval

end Counting
