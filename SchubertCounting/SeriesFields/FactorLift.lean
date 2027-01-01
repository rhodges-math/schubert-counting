module

public import SchubertCounting.SeriesFields.MonicFactors
public import SchubertCounting.SeriesFields.PowerSeriesHensel
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Div

/-!
# Lifting coprime factorizations over a power series ring

Let `Q` be a monic polynomial over `K⟦t⟧` whose reduction modulo `t` factors as `f₀ * g₀` with
`f₀`, `g₀` monic and coprime. Then `Q = f * g` with `f`, `g` monic and `f` of the same degree as
`f₀`. This is the lifting step in the proof that the iterated Puiseux fields are algebraically
closed: the differential of multiplication on monic factors, `(u, v) ↦ u g₀ + f₀ v` with
`deg u < deg f₀`, `deg v < deg g₀`, is an isomorphism by coprimality, so the factorization lifts by
the degree recursion of `SeriesFields.existsUnique_powerSeries_zero`.
-/

@[expose] public section

namespace SeriesFields

open Polynomial Matrix

variable {K : Type*} [Field K] {p q : ℕ}

private theorem degree_mul_lt_add {u g : K[X]} (hu : u.degree < p) (hg : g.natDegree = q)
    (hg0 : g ≠ 0) : (u * g).degree < ↑(p + q) := by
  by_cases hu0 : u = 0
  · simp [hu0]
  rw [degree_mul, degree_eq_natDegree hu0, degree_eq_natDegree hg0, hg]
  rw [degree_eq_natDegree hu0] at hu
  have : u.natDegree < p := by exact_mod_cast hu
  exact_mod_cast (by omega : u.natDegree + q < p + q)

/-- The residue Jacobian of the factor system at a coprime factorization is invertible. -/
theorem isUnit_det_jacobianAt_factor (f₀ g₀ : K[X]) (hf : f₀.Monic) (hg : g₀.Monic)
    (hp : f₀.natDegree = p) (hq : g₀.natDegree = q) (hcop : IsCoprime f₀ g₀) :
    IsUnit (jacobianAt (factorEquations p q (f₀ * g₀))
      (Sum.elim (fun i => f₀.coeff i) fun j => g₀.coeff j)).det := by
  set x₀ : Fin p ⊕ Fin q → K := Sum.elim (fun i => f₀.coeff i) fun j => g₀.coeff j
  set J := jacobianAt (factorEquations p q (f₀ * g₀)) x₀
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  suffices key : ∀ d, J *ᵥ d = 0 → d = 0 by
    intro w w' h
    exact sub_eq_zero.1 (key _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  intro d hd
  have hf₀ : monicOf (x₀ ∘ Sum.inl) = f₀ := (eq_monicOf hf hp).symm
  have hg₀ : monicOf (x₀ ∘ Sum.inr) = g₀ := (eq_monicOf hg hq).symm
  set u := linOf (d ∘ Sum.inl)
  set w := linOf (d ∘ Sum.inr)
  -- Taylor expansion over `K[t]` in the direction `t • d`
  let t : K[X] := X
  have hcoeff : ∀ v : Fin p ⊕ Fin q, (u * g₀ + f₀ * w).coeff (finSumFinEquiv v) = 0 := by
    intro v
    let I := Ideal.span {t}
    have hT := eval_add_sub_sub_mem I ((factorEquations p q (f₀ * g₀) v).map C) (C ∘ x₀)
      (fun s => t * C (d s)) fun s => Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hT
    have h1 : MvPolynomial.eval (C ∘ x₀) ((factorEquations p q (f₀ * g₀) v).map C) = 0 := by
      rw [← hom_eval_eq, eval_factorEquations, hf₀, hg₀, sub_self, coeff_zero, map_zero]
    have h2 : ∑ s, MvPolynomial.eval (C ∘ x₀)
        (MvPolynomial.pderiv s ((factorEquations p q (f₀ * g₀) v).map C)) * (t * C (d s)) = 0 := by
      have : ∀ s, MvPolynomial.eval (C ∘ x₀)
          (MvPolynomial.pderiv s ((factorEquations p q (f₀ * g₀) v).map C)) = C (J v s) := by
        intro s
        rw [MvPolynomial.pderiv_map, ← hom_eval_eq]; rfl
      simp only [this]
      have hv := congrFun hd v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv
      rw [← mul_zero t, ← C_0, ← hv, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [C_mul]; ring
    rw [h1, h2, sub_zero, sub_zero, MvPolynomial.eval_map, eval₂_factorEquations] at hT
    have hsplit : ∀ {m : ℕ} (r : Fin p ⊕ Fin q → K) (ι : Fin m → Fin p ⊕ Fin q),
        monicOf ((C ∘ x₀ + fun s => t * C (r s)) ∘ ι) =
          monicOf ((C ∘ x₀) ∘ ι) + C t * (linOf (r ∘ ι)).map C := by
      intro m r ι
      rw [show (C ∘ x₀ + fun s => t * C (r s)) ∘ ι = (C ∘ x₀) ∘ ι + fun i => t * C (r (ι i))
        from rfl, monicOf_add, linOf_mul_left, map_linOf]; rfl
    rw [hsplit, hsplit, Function.comp_assoc, Function.comp_assoc, ← map_monicOf, ← map_monicOf,
      hf₀, hg₀, Polynomial.map_mul] at hT
    have e : (f₀.map C + C t * u.map C) * (g₀.map C + C t * w.map C) - f₀.map C * g₀.map C =
        C t * (u * g₀ + f₀ * w).map C + C (t ^ 2) * (u * w).map C := by
      simp only [Polynomial.map_add, Polynomial.map_mul, C_pow]; ring
    rw [e, coeff_add, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map] at hT
    have h3 : t ^ 2 ∣ t * C ((u * g₀ + f₀ * w).coeff (finSumFinEquiv v)) :=
      (dvd_add_left (dvd_mul_right _ _)).1 hT
    rw [pow_two, mul_dvd_mul_iff_left X_ne_zero, X_dvd_iff, coeff_C_zero] at h3
    exact h3
  have hzero : u * g₀ + f₀ * w = 0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n < p + q
    · have := hcoeff (finSumFinEquiv.symm ⟨n, hn⟩)
      rwa [Equiv.apply_symm_apply] at this
    · refine coeff_eq_zero_of_degree_lt ((degree_add_le _ _).trans_lt (max_lt ?_ ?_) |>.trans_le
        (by exact_mod_cast not_lt.1 hn : ((p + q : ℕ) : WithBot ℕ) ≤ n))
      · exact degree_mul_lt_add (degree_linOf_lt _) hq hg.ne_zero
      · rw [mul_comm, add_comm p q]
        exact degree_mul_lt_add (degree_linOf_lt _) hp hf.ne_zero
  have hu : u = 0 := by
    have hdvd : f₀ ∣ u * g₀ := ⟨-w, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hzero⟩
    refine eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hdvd) ?_
    rw [degree_eq_natDegree hf.ne_zero, hp]; exact degree_linOf_lt _
  have hw : w = 0 := by
    rw [hu, zero_mul, zero_add] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hf.ne_zero
  rw [linOf_eq_zero_iff] at hu hw
  funext s
  cases s with
  | inl i => exact congrFun hu i
  | inr j => exact congrFun hw j

/-- The factor equations commute with ring homomorphisms of coefficients. -/
theorem map_factorEquations {S B : Type*} [CommRing S] [CommRing B] (φ : S →+* B) (Q : S[X])
    (v : Fin p ⊕ Fin q) :
    MvPolynomial.map φ (factorEquations p q Q v) = factorEquations p q (Q.map φ) v := by
  have hC : (MvPolynomial.map φ).comp MvPolynomial.C =
      (MvPolynomial.C : B →+* MvPolynomial (Fin p ⊕ Fin q) B).comp φ :=
    RingHom.ext fun a => by simp
  rw [factorEquations, factorEquations, ← coeff_map, Polynomial.map_sub, Polynomial.map_mul,
    map_monicOf, map_monicOf, Polynomial.map_map, hC, ← Polynomial.map_map]
  simp only [Function.comp_def, MvPolynomial.map_X]

/-- **Lifting coprime factorizations.** If the reduction modulo `t` of a monic polynomial `Q`
over `K⟦t⟧` is the product of coprime monic polynomials `f₀`, `g₀`, then `Q` is the product of
monic polynomials of the same degrees. -/
theorem exists_monic_factors_lift (Q : (PowerSeries K)[X]) (hQ : Q.Monic) (f₀ g₀ : K[X])
    (hf : f₀.Monic) (hg : g₀.Monic) (hcop : IsCoprime f₀ g₀)
    (hfac : Q.map PowerSeries.constantCoeff = f₀ * g₀) :
    ∃ f g : (PowerSeries K)[X], f.Monic ∧ g.Monic ∧ f.natDegree = f₀.natDegree ∧
      g.natDegree = g₀.natDegree ∧ Q = f * g := by
  set p := f₀.natDegree
  set q := g₀.natDegree
  set x₀ : Fin p ⊕ Fin q → K := Sum.elim (fun i => f₀.coeff i) fun j => g₀.coeff j
  have hf₀ : monicOf (x₀ ∘ Sum.inl) = f₀ := (eq_monicOf hf rfl).symm
  have hg₀ : monicOf (x₀ ∘ Sum.inr) = g₀ := (eq_monicOf hg rfl).symm
  have hres : residueSystem (factorEquations p q Q) = factorEquations p q (f₀ * g₀) := by
    funext v; rw [residueSystem, map_factorEquations, hfac]
  have h0 : ∀ v, MvPolynomial.eval x₀ (residueSystem (factorEquations p q Q) v) = 0 := by
    intro v
    rw [hres, eval_factorEquations, hf₀, hg₀, sub_self, coeff_zero]
  have hJ : IsUnit (jacobianAt (residueSystem (factorEquations p q Q)) x₀).det := by
    rw [hres]; exact isUnit_det_jacobianAt_factor f₀ g₀ hf hg rfl rfl hcop
  obtain ⟨x, ⟨-, hxF⟩, -⟩ := existsUnique_powerSeries_zero _ x₀ h0 hJ
  refine ⟨monicOf (x ∘ Sum.inl), monicOf (x ∘ Sum.inr), monicOf_monic _, monicOf_monic _,
    natDegree_monicOf _, natDegree_monicOf _, ?_⟩
  have hQdeg : Q.natDegree = p + q := by
    rw [← hQ.natDegree_map PowerSeries.constantCoeff, hfac, hf.natDegree_mul hg]
  have hfg : (monicOf (x ∘ Sum.inl) * monicOf (x ∘ Sum.inr)).natDegree = p + q := by
    rw [(monicOf_monic _).natDegree_mul (monicOf_monic _), natDegree_monicOf, natDegree_monicOf]
  ext n : 2
  by_cases hn : n < p + q
  · have := hxF (finSumFinEquiv.symm ⟨n, hn⟩)
    rw [eval_factorEquations, Equiv.apply_symm_apply, coeff_sub, sub_eq_zero] at this
    exact this.symm
  · rcases (not_lt.1 hn).eq_or_lt with h | h
    · rw [← h]
      have h1 := hQ.coeff_natDegree
      have h2 := ((monicOf_monic (x ∘ Sum.inl)).mul (monicOf_monic (x ∘ Sum.inr))).coeff_natDegree
      rw [hQdeg] at h1
      rw [hfg] at h2
      rw [h1, h2]
    · rw [coeff_eq_zero_of_natDegree_lt (hQdeg ▸ h), coeff_eq_zero_of_natDegree_lt (hfg ▸ h)]

end SeriesFields
