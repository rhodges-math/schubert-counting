module

public import SchubertCounting.Paper.CountingVectorValuationClear
public import SchubertCounting.Paper.CountingScalarBlocks

/-!
# The claims (6.14) and (6.15) in the proof of Corollary 6.13

Let `A` be a pencil of size `t ≤ s`. The determinant and the adjugate entries of `A(qZ)` are
polynomials in `q` over `K(𝐗,𝐘)`; the exponent `α_i` of `q_i` in a monomial is its degree in the
entries of `Z_i`. Every such monomial has `Σ α_i ≤ s h²` (6.14). If `d_ν ν(q_i) ∈ [-R', R']^k`
for every `i`, its valuation `γ = Σ α_i ν(q_i)` has `d_ν γ ∈ [-s h² R', s h² R']^k`, so two such
valuations differ by a vector in `d_ν⁻¹ [-R, R]^k` with `R = 2 s h² R'` (6.15). Both
substitutions `Z_i ↦ q_i Z_i` and `Z_i ↦ π^{a_i} Z_i` preserve invertibility.

* `PencilMonomial`: `q^α` is a monomial of `det A(qZ)` or of an entry of `adj A(qZ)`.
* `monomial_degree_bound`: **(6.14)**.
* `monomial_valuation_bound`, `monomial_valuation_difference`: **(6.15)**.
* `isUnit_qSquare_iff_initial`, `isUnit_substitutions`: invertibility is preserved.
-/

@[expose] public section

namespace Counting.VectorBlocks

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields OrderPrice VectorValuation
  ScalarBlocks FixedJoin

noncomputable section

variable {k : Type} [Field k] {g r h : ℕ} {σ : Type} [Fintype σ]
  {m : Fin g ⊕ Fin r → σ} {t s N : ℕ}

/-- **The monomials of the proof of Corollary 6.13**: `q^e` has a nonzero coefficient in
`det A(qZ)` or in an entry of `adj A(qZ)`. -/
def PencilMonomial (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k) (e : σ →₀ ℕ) :
    Prop :=
  e ∈ (qSquarePoly k h m C).det.support ∨
    ∃ P Q, e ∈ ((qSquarePoly k h m C).adjugate P Q).support

omit [Fintype σ] in
/-- The determinant and the adjugate entries of `A(qZ)` have total degree at most `t h²`. -/
theorem small_pencilMonomial (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k)
    {e : σ →₀ ℕ} (he : PencilMonomial (h := h) (m := m) C e) :
    ∃ p : MvPolynomial σ (TensorGenField k (Fin g) (Fin r) h h),
      Small m (t * h * h) p ∧ e ∈ p.support := by
  have hcard : Fintype.card ((Fin t × Fin h) × Fin h) = t * h * h := by simp
  rcases he with he | ⟨P, Q, he⟩
  · exact ⟨_, hcard ▸ small_det _ (small_qSquarePoly k h m C), he⟩
  · exact ⟨_, hcard ▸ small_adjugate _ (small_qSquarePoly k h m C) P Q, he⟩

omit [Fintype σ] in
/-- **(6.14).** For a pencil of size `t ≤ s`, every monomial `q^α` of `det A(qZ)` or of an
entry of `adj A(qZ)` has `Σ α_i ≤ s h²`. -/
theorem monomial_degree_bound (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k)
    (hts : t ≤ s) {e : σ →₀ ℕ} (he : PencilMonomial (h := h) (m := m) C e) :
    (e.sum fun _ n => n) ≤ s * h * h := by
  obtain ⟨p, hp, hep⟩ := small_pencilMonomial C he
  exact (le_totalDegree hep).trans (hp.2.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hts)))

variable [LinearOrder σ]

omit [Fintype σ] [LinearOrder σ] in
/-- **The valuation of a monomial.** If `D ν(q_{m(l)}) ∈ [-R', R']^N` for every `l`, a monomial
of the proof of Corollary 6.13 has valuation `γ` with `D γ ∈ [-s h² R', s h² R']^N`. -/
theorem monomial_valuation_bound (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k)
    (hts : t ≤ s) {D R' : ℤ} (hR : 0 ≤ R') {W : σ → Lex (Fin N → ℚ)}
    (hW : ∀ l, IntDigits D R' (ofLex (W (m l)))) {e : σ →₀ ℕ}
    (he : PencilMonomial (h := h) (m := m) C e) :
    IntDigits D ((s * h * h : ℕ) * R') (ofLex (gaussCosts W e)) := by
  obtain ⟨p, hp, hep⟩ := small_pencilMonomial C he
  have hle : (t * h * h : ℕ) ≤ (s * h * h : ℕ) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hts)
  exact (intDigits_gaussCosts hR hW hp hep).mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hR)

omit [Fintype σ] [LinearOrder σ] in
/-- **(6.15).** Two monomial valuations `γ₁, γ₂` of the proof of Corollary 6.13 satisfy
`γ₁ - γ₂ ∈ D⁻¹ [-R, R]^N` with `R = 2 s h² R'`. -/
theorem monomial_valuation_difference
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k) (hts : t ≤ s) {D R' : ℤ}
    (hR : 0 ≤ R') {W : σ → Lex (Fin N → ℚ)} (hW : ∀ l, IntDigits D R' (ofLex (W (m l))))
    {e₁ e₂ : σ →₀ ℕ} (he₁ : PencilMonomial (h := h) (m := m) C e₁)
    (he₂ : PencilMonomial (h := h) (m := m) C e₂) :
    IntDigits D (2 * (s * h * h : ℕ) * R')
      (ofLex (gaussCosts W e₁) - ofLex (gaussCosts W e₂)) :=
  ((monomial_valuation_bound C hts hR hW he₁).sub
    (monomial_valuation_bound C hts hR hW he₂)).mono (le_of_eq (by ring))

variable (k h m)

omit [LinearOrder σ] in
/-- **The substitution `Z_i ↦ q_i Z_i` preserves invertibility**: `A(qZ)` is invertible exactly
when `A(Z)` is. -/
theorem isUnit_qSquare_iff_initial (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k) :
    IsUnit (qSquare k h m C) ↔ IsUnit (scalarOrdinarySquare C 0 h h) :=
  (isUnit_scalarOrdinarySquare_iff k h m C 0).symm

omit [LinearOrder σ] in
/-- **Both substitutions preserve invertibility**: for all integer exponents `a`, the matrices
`A(π^a Z)` and `A(qZ)` are invertible exactly when `A(Z)` is. -/
theorem isUnit_substitutions (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k)
    (a : Fin g ⊕ Fin r → ℤ) :
    (IsUnit (scalarOrdinarySquare C a h h) ↔ IsUnit (scalarOrdinarySquare C 0 h h)) ∧
      (IsUnit (qSquare k h m C) ↔ IsUnit (scalarOrdinarySquare C 0 h h)) :=
  ⟨isUnit_scalarOrdinarySquare_cost_iff C a, isUnit_qSquare_iff_initial k h m C⟩

end

end Counting.VectorBlocks
