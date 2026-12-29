import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Monic factors as unknowns

A monic polynomial of degree `p` is `X ^ p + ∑_{i < p} yᵢ X ^ i`. Treating the lower coefficients
of two monic factors of degrees `p` and `q` as unknowns, the identity `f * g = Q` for a monic `Q`
of degree `p + q` becomes a square system of `p + q` polynomial equations in `p + q` unknowns. This
is the system used to lift factorizations in the proof that the iterated Puiseux
fields are algebraically closed.
-/

namespace SeriesFields

open Polynomial

variable {S B : Type*} [CommRing S] [CommRing B] {p q : ℕ}

/-- The polynomial `∑_{i < p} yᵢ X ^ i`. -/
noncomputable def linOf (y : Fin p → S) : S[X] :=
  ∑ i : Fin p, C (y i) * X ^ (i : ℕ)

/-- The monic polynomial `X ^ p + ∑_{i < p} yᵢ X ^ i`. -/
noncomputable def monicOf (y : Fin p → S) : S[X] :=
  X ^ p + linOf y

/-- The coefficients of `∑ yᵢ Xⁱ` are the `yᵢ` below `p` and `0` above. -/
theorem coeff_linOf (y : Fin p → S) (n : ℕ) :
    (linOf y).coeff n = if h : n < p then y ⟨n, h⟩ else 0 := by
  simp only [linOf, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      have : n ≠ (i : ℕ) := fun e => hi (Fin.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : n ≠ (i : ℕ) := fun e => h (e ▸ i.2)
    simp [this]

/-- The polynomial `∑_{i<p} yᵢ Xⁱ` has degree below `p`. -/
theorem degree_linOf_lt (y : Fin p → S) : (linOf y).degree < p :=
  degree_sum_fin_lt y

/-- Mapping coefficients commutes with `∑ yᵢ Xⁱ`. -/
theorem map_linOf (φ : S →+* B) (y : Fin p → S) : (linOf y).map φ = linOf (φ ∘ y) := by
  simp [linOf, Polynomial.map_sum]

/-- The polynomial `∑ yᵢ Xⁱ` is additive in `y`. -/
theorem linOf_add (y z : Fin p → S) : linOf (y + z) = linOf y + linOf z := by
  simp [linOf, Finset.sum_add_distrib, add_mul]

/-- The polynomial `∑ yᵢ Xⁱ` is linear in `y`. -/
theorem linOf_mul_left (a : S) (y : Fin p → S) :
    linOf (fun i => a * y i) = C a * linOf y := by
  simp [linOf, Finset.mul_sum, mul_assoc]

/-- The polynomial `∑_{i<p} yᵢ Xⁱ` vanishes only for `y = 0`. -/
theorem linOf_eq_zero_iff (y : Fin p → S) : linOf y = 0 ↔ y = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => by simp [h, linOf]⟩
  have := congrArg (coeff · (i : ℕ)) h
  simpa [coeff_linOf] using this

/-- The polynomial `X^p + ∑_{i<p} yᵢ Xⁱ` is monic. -/
theorem monicOf_monic (y : Fin p → S) : (monicOf y).Monic :=
  monic_X_pow_add (degree_linOf_lt y)

/-- The polynomial `X^p + ∑_{i<p} yᵢ Xⁱ` has degree `p`. -/
theorem natDegree_monicOf [Nontrivial S] (y : Fin p → S) : (monicOf y).natDegree = p := by
  rw [monicOf, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_linOf_lt y

/-- Mapping coefficients commutes with `X^p + ∑ yᵢ Xⁱ`. -/
theorem map_monicOf (φ : S →+* B) (y : Fin p → S) : (monicOf y).map φ = monicOf (φ ∘ y) := by
  simp [monicOf, map_linOf]

/-- Perturbing the lower coefficients of `X^p + ∑ yᵢ Xⁱ` adds `∑ zᵢ Xⁱ`. -/
theorem monicOf_add (y z : Fin p → S) : monicOf (y + z) = monicOf y + linOf z := by
  rw [monicOf, monicOf, linOf_add, add_assoc]

/-- A monic polynomial of degree `p` is `monicOf` of its lower coefficients. -/
theorem eq_monicOf {f : S[X]} (hf : f.Monic) (hp : f.natDegree = p) :
    f = monicOf fun i : Fin p => f.coeff i := by
  subst hp
  conv_lhs => rw [hf.as_sum]
  rw [monicOf, linOf, Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]

variable (p q) in
/-- The equations `coeff_k (f * g - Q) = 0`, `k < p + q`, in the lower coefficients of monic
factors `f`, `g` of degrees `p`, `q`. -/
noncomputable def factorEquations (Q : S[X]) (v : Fin p ⊕ Fin q) :
    MvPolynomial (Fin p ⊕ Fin q) S :=
  ((monicOf fun i => MvPolynomial.X (Sum.inl i)) * (monicOf fun j => MvPolynomial.X (Sum.inr j)) -
    Q.map MvPolynomial.C).coeff (finSumFinEquiv v)

/-- Evaluating the factor equations gives the coefficients of `f g − Q`. -/
theorem eval₂_factorEquations (Q : S[X]) (ψ : S →+* B) (z : Fin p ⊕ Fin q → B)
    (v : Fin p ⊕ Fin q) :
    MvPolynomial.eval₂ ψ z (factorEquations p q Q v) =
      (monicOf (z ∘ Sum.inl) * monicOf (z ∘ Sum.inr) - Q.map ψ).coeff (finSumFinEquiv v) := by
  have hC : (MvPolynomial.eval₂Hom ψ z).comp MvPolynomial.C = ψ :=
    RingHom.ext fun a => by simp
  rw [factorEquations, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, Polynomial.map_sub,
    Polynomial.map_mul, map_monicOf, map_monicOf, Polynomial.map_map, hC]
  simp only [Function.comp_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-- The factor equations at `z` are the coefficients of `f g − Q`. -/
theorem eval_factorEquations (Q : S[X]) (z : Fin p ⊕ Fin q → S) (v : Fin p ⊕ Fin q) :
    MvPolynomial.eval z (factorEquations p q Q v) =
      (monicOf (z ∘ Sum.inl) * monicOf (z ∘ Sum.inr) - Q).coeff (finSumFinEquiv v) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_factorEquations, Polynomial.map_id]

end SeriesFields
