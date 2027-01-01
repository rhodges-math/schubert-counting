module

public import SchubertCounting.Paper.CountingLabelValue
public import SchubertCounting.SeriesFields.Main

/-!
# Values of polynomials at points of independent values (§2.6)

At a point `q` of `𝔽 = IterPuiseux N` whose coordinates are nonzero with values `W` linearly
independent over `ℚ`, distinct monomials have distinct values. Hence a nonzero polynomial `f`
does not vanish at `q`, and its value there is `ν f = polyVec W f`, the least value of a monomial
of `f` (§2.6).
* `valVec_sum_of_lt`: a sum whose summand `a₀` has value strictly below all other nonzero
  summands is nonzero, with the value of `a₀`.
* `aeval_ne_zero`, `valVec_aeval`: the value of `f(q)`.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux MvPolynomial

variable {b : ℕ}

/-- **A unique lowest summand**: if the summand at `a₀` is nonzero and has value strictly below
that of every other nonzero summand, the sum is nonzero and has the value of `a₀`. -/
theorem valVec_sum_of_lt {α : Type*} (s : Finset α) (f : α → IterPuiseux b) {a₀ : α}
    (ha₀ : a₀ ∈ s) (h0 : f a₀ ≠ 0)
    (hlt : ∀ a ∈ s, a ≠ a₀ → f a ≠ 0 → toLex (valVec b (f a₀)) < toLex (valVec b (f a))) :
    ∑ a ∈ s, f a ≠ 0 ∧ valVec b (∑ a ∈ s, f a) = valVec b (f a₀) := by
  classical
  have hlt' : ∀ a ∈ s.erase a₀, val b (f a₀) < val b (f a) := by
    intro a ha
    obtain ⟨hne, has⟩ := Finset.mem_erase.1 ha
    by_cases hfa : f a = 0
    · rw [hfa, AddValuation.map_zero, val_of_ne_zero b h0]
      exact WithTop.coe_lt_top _
    · rw [val_of_ne_zero b h0, val_of_ne_zero b hfa, WithTop.coe_lt_coe]
      exact hlt a has hne hfa
  have htop : val b (f a₀) ≠ ⊤ := by
    rw [val_of_ne_zero b h0]; exact WithTop.coe_ne_top
  have hsum := AddValuation.map_lt_sum (val b) htop hlt'
  have heq : val b (∑ a ∈ s, f a) = val b (f a₀) := by
    rw [← Finset.add_sum_erase s f ha₀]
    exact AddValuation.map_add_eq_of_lt_left (val b) hsum
  have hne : ∑ a ∈ s, f a ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at heq
    exact htop heq.symm
  refine ⟨hne, ?_⟩
  rw [val_of_ne_zero b hne, val_of_ne_zero b h0, WithTop.coe_inj] at heq
  exact toLex.injective heq

variable {d : ℕ}

/-- The value of a monomial term `c q^α` with `c ≠ 0` is `α · W`. -/
theorem valVec_term {q : Fin d → IterPuiseux b} (hq : ∀ i, q i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (α : Fin d →₀ ℕ) :
    algebraMap ℂ (IterPuiseux b) c * ∏ i, q i ^ α i ≠ 0 ∧
      valVec b (algebraMap ℂ (IterPuiseux b) c * ∏ i, q i ^ α i) =
        expVal (fun i => valVec b (q i)) α := by
  have hc' : algebraMap ℂ (IterPuiseux b) c ≠ 0 := (map_ne_zero _).2 hc
  have hp : ∏ i, q i ^ α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hq i)
  refine ⟨mul_ne_zero hc' hp, ?_⟩
  rw [valVec_mul b hc' hp, valVec_algebraMap b hc, zero_add,
    valVec_prod b _ _ fun i _ => pow_ne_zero _ (hq i), expVal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valVec_pow b (hq i), Nat.cast_smul_eq_nsmul]

/-- **The value of a polynomial at a point of independent values** (§2.6): `f(q) ≠ 0` and
`ν f(q) = polyVec W f` for `f ≠ 0`, with `W` the values of the coordinates of `q`. -/
theorem aeval_valVec {q : Fin d → IterPuiseux b} (hq : ∀ i, q i ≠ 0)
    (hW : LinearIndependent ℚ fun i => valVec b (q i)) {f : MvPolynomial (Fin d) ℂ}
    (hf : f ≠ 0) :
    aeval q f ≠ 0 ∧ valVec b (aeval q f) = polyVec (fun i => valVec b (q i)) f := by
  set W := fun i => valVec b (q i)
  rw [aeval_def, eval₂_eq']
  have hmem := lowExp_mem W hf
  have h0 := valVec_term hq (mem_support_iff.1 hmem) (lowExp W f)
  obtain ⟨hne, hv⟩ := valVec_sum_of_lt f.support
    (fun α => algebraMap ℂ (IterPuiseux b) (f.coeff α) * ∏ i, q i ^ α i) hmem h0.1
    fun α hα hne _ => by
      rw [h0.2, (valVec_term hq (mem_support_iff.1 hα) α).2, expVal_lowExp W hf]
      exact polyVec_lt_expVal hW hα hne
  exact ⟨hne, by rw [hv, h0.2, expVal_lowExp W hf]⟩

/-- A nonzero polynomial does not vanish at a point of independent values. -/
theorem aeval_ne_zero {q : Fin d → IterPuiseux b} (hq : ∀ i, q i ≠ 0)
    (hW : LinearIndependent ℚ fun i => valVec b (q i)) {f : MvPolynomial (Fin d) ℂ}
    (hf : f ≠ 0) : aeval q f ≠ 0 :=
  (aeval_valVec hq hW hf).1

end Counting
