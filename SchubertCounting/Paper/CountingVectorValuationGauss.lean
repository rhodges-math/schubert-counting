module

public import SchubertCounting.Paper.CountingVectorValuationBounds

/-!
# Gauss values under the packing (Corollary 6.13)

Let `x = P/Δ` with `P` and `Δ` polynomials in the variables `q_{m(l)}` of total degree at most
`B`, and suppose `DW(q_{m(l)}) ∈ [-R, R]^N`. A monomial `q^α` of `P` or `Δ` has valuation
`∑ α_i W_i`, whose digits `D ∑ α_i W_i` lie in `[-BR, BR]`. With `T = 2BR` and `β = 2T + 1` the
packing `λ` therefore preserves all comparisons among these valuations, and the Gauss value of
`x` at the integer costs `a = λ ∘ W` is `λ` of its Gauss value at the costs `W`.

* `intDigits_gaussCosts`: the digit bound for a monomial valuation.
* `gaussValue_pack`: the identity `ν_a(x) = λ(ν_W(x))`.
-/

@[expose] public section

namespace Counting.VectorValuation

open CentralMultivar GaussSeries MvPolynomial

noncomputable section

variable {TF : Type*} [Field TF] {σ ι : Type*} {m : ι → σ} {N : ℕ}

/-- **Digit bound.** A monomial of a small polynomial has valuation `γ` with
`Dγ ∈ [-BR, BR]^N`. -/
theorem intDigits_gaussCosts {B : ℕ} {D R : ℤ} (hR : 0 ≤ R)
    {W : σ → Lex (Fin N → ℚ)} (hW : ∀ l, IntDigits D R (ofLex (W (m l))))
    {p : MvPolynomial σ TF} (hp : Small m B p) {e : σ →₀ ℕ} (he : e ∈ p.support) :
    IntDigits D (B * R) (ofLex (gaussCosts W e)) := by
  have hsupp : ∀ i ∈ e.support, IntDigits D R (ofLex (W i)) := by
    intro i hi
    have hv : i ∈ p.vars := (mem_vars_iff_mem_support i).2 ⟨e, he, hi⟩
    obtain ⟨l, rfl⟩ := (mem_supported.1 hp.1) hv
    exact hW l
  have hdeg : (e.sum fun _ n => n) ≤ B := (le_totalDegree he).trans hp.2
  have hsum : ofLex (gaussCosts W e) = ∑ i ∈ e.support, ((e i : ℤ) : ℚ) • ofLex (W i) := by
    change ofLex (e.sum fun i n => n • W i) = _
    rw [Finsupp.sum]
    change ∑ i ∈ e.support, e i • ofLex (W i) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  rw [hsum]
  refine (intDigits_sum _ _ (fun i => |(e i : ℤ)| * R) fun i hi => (hsupp i hi).zsmul _).mono ?_
  simp only [Nat.abs_cast]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hR
  rw [Finsupp.sum] at hdeg
  exact_mod_cast hdeg

/-- Additive maps commute with the extension of costs to monomials. -/
theorem gaussCosts_comp {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
    (φ : Γ →+ Γ') (w : σ → Γ) : gaussCosts (φ ∘ w) = φ.comp (gaussCosts w) := by
  refine Finsupp.addHom_ext fun i n => ?_
  rw [AddMonoidHom.comp_apply, gaussCosts_single, gaussCosts_single, map_nsmul,
    Function.comp_apply]

variable [Fintype σ] [LinearOrder σ] [WellFoundedLT σ]

/-- **The Gauss value at the packed costs.** If `Δ x = P` with `P`, `Δ` small of degree `B`,
`DW(q_{m(l)}) ∈ [-R, R]^N`, `β = 2T + 1` for `T = 2BR`, and the integer costs `a` satisfy
`a = λ ∘ W`, then `ν_a(x) = λ(ν_W(x))`. -/
theorem gaussValue_pack {B : ℕ} {D R β : ℤ} (hD : 0 < D) (hR : 0 ≤ R)
    (hβ : β = 2 * (2 * B * R) + 1) (W : σ → Lex (Fin N → ℚ))
    (hW : ∀ l, IntDigits D R (ofLex (W (m l)))) (a : σ → ℤ)
    (ha : ∀ x, (a x : ℚ) = VectorValuation.pack N D β (W x)) {x : Frac TF σ}
    (p q : MvPolynomial σ TF) (hq : q ≠ 0) (h : ofPoly q * x = ofPoly p)
    (hp : Small m B p) (hq' : Small m B q) :
    (fractionGaussValue (gaussCosts a) x).map (Int.cast : ℤ → ℚ) =
      (fractionGaussValue (gaussCosts W) x).map (VectorValuation.pack N D β) := by
  have hT : (0 : ℤ) ≤ 2 * B * R := by positivity
  have hβ' : 2 * (2 * B * R) < β := by omega
  have hcast := fractionGaussValue_comp_of_clear (Int.castAddHom ℚ) (gaussCosts a) p q hq h
    (fun _ _ _ _ hst => by simpa using hst) (fun _ _ _ _ hst => by simpa using hst)
  have hcosts : (Int.castAddHom ℚ).comp (gaussCosts a) =
      (VectorValuation.pack N D β).comp (gaussCosts W) := by
    rw [← gaussCosts_comp, ← gaussCosts_comp]
    congr 1
    funext x
    exact ha x
  have hmono (r : MvPolynomial σ TF) (hr : Small m B r) :
      ∀ s ∈ r.coeff.support, ∀ t ∈ r.coeff.support, gaussCosts W s < gaussCosts W t →
        VectorValuation.pack N D β (gaussCosts W s) <
          VectorValuation.pack N D β (gaussCosts W t) := by
    intro s hs t ht hst
    have hd : IntDigits D (B * R + B * R) (ofLex (gaussCosts W t) - ofLex (gaussCosts W s)) :=
      (intDigits_gaussCosts hR hW hr ht).sub (intDigits_gaussCosts hR hW hr hs)
    have hd' : IntDigits D (2 * B * R) (ofLex (gaussCosts W t) - ofLex (gaussCosts W s)) := by
      refine hd.mono (le_of_eq ?_)
      ring
    exact (pack_lt_pack_iff hD hT hβ' hd').2 hst
  have hpack := fractionGaussValue_comp_of_clear (VectorValuation.pack N D β) (gaussCosts W) p q
    hq h (hmono p hp) (hmono q hq')
  exact (hcast.symm.trans (by rw [hcosts])).trans hpack

end

end Counting.VectorValuation
