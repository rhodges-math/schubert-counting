module

public import SchubertCounting.Paper.CountingSpecPrimeChart
public import SchubertCounting.Paper.CountingSpecAnchor
public import SchubertCounting.Paper.CountingCharTwoPadic

/-! # The two criteria in the proof of Lemma 5.22

Lemma 5.15 with `r = 1`, `𝕀 = ℤ`, `K_gen = ℚ`, `K_sp = 𝔽_l` and `ord = ord_l`, for
`P = Inc(q)` over `ℤ[q]`. `d_p(τ)` is the minimum (5.16) (`primeMin`), `ν_τ` the Gauss
valuation on `ℚ(q,t)` with `ν_τ(c) = τ ord_l(c)`, `ν_τ(q) = Val_{ω^δ}(L)`, `ν_τ(t_a) = ω_a^δ`.

* `ordl l`: the `l`-adic valuation on `ℚ`; `ordSeparates_ordl`: it satisfies the hypothesis of
  Lemmas 5.13 and 5.15.
* `prime_criteria_finite`: **(5.23)**.
* `prime_valuation_path`: **(5.25)**, `ν_τ(g_p) = d_p(τ)` for `g = Ψ_𝒜(q,t)`.
* `prime_criteria_rational`: **(5.24)**.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial Matrix Finset Filter GaussSeries BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

/-- **The `l`-adic valuation `ord_l` on `ℚ`.** -/
abbrev ordl (l : ℕ) [Fact l.Prime] : AddValuation ℚ (WithTop ℝ) := scaledPadicVal l 1 zero_le_one

/-- `ord_l(c) = 0` for integers `c` prime to `l` and `ord_l(c) > 0` for nonzero multiples. -/
theorem ordSeparates_ordl (l : ℕ) [Fact l.Prime] :
    OrdSeparates (Int.castRingHom (ZMod l)) (ordl l) := by
  intro c hc
  have hq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  simp only [algebraMap_int_eq, eq_intCast]
  rw [scaledPadicVal_apply l hq, one_mul, padicValRat.of_int, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    rw [padicValInt.eq_zero_of_not_dvd h]
    simp
  · intro h
    have h1 := ((padicValInt_dvd_iff 1 c).mp (by simpa using h)).resolve_left hc
    exact WithTop.coe_pos.mpr (by exact_mod_cast h1)

private theorem kron_map {R S ρ κ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (X : Matrix ρ κ R) :
    (X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) R)).map f = X.map f ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) S) := by
  ext x y
  simp only [Matrix.map_apply, kroneckerMap_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Lbl" => Label n (numParams a₁ a₂ ζ)
local notation "σ" => Fin (numParams a₁ a₂ ζ)

/-- `Inc(q)` over `ℤ[q]` as an array of `1 × 1` blocks. -/
def scalarBlock : Matrix (LowerPos n × Fin 1) (AllowedPos ζ × Fin 1) (MvPolynomial σ ℤ) :=
  formalMatZ a₁ a₂ ζ ⊗ₖ 1

/-- Modulo `l`, `Inc(q)` over `ℤ[q]` specializes to `Inc(q) ⊗ Id_1` over `𝔽_l[q]`. -/
theorem scalarBlock_spec (l : ℕ) [Fact l.Prime] :
    (scalarBlock u v w).map (MvPolynomial.map (Int.castRingHom (ZMod l))) =
      incPoly (ZMod l) a₁ a₂ ζ ⊗ₖ 1 :=
  kron_map _ _

private theorem genFrac_int : genFrac (𝕀 := ℤ) ℚ σ = intFrac ℚ σ := by
  simp only [genFrac, intFrac, algebraMap_int_eq]

/-- Over `ℚ(q)`, the array is `Inc(q) ⊗ Id_1`. -/
theorem scalarBlock_gen : (scalarBlock u v w).map (genFrac ℚ σ) = incFrac ℚ a₁ a₂ ζ ⊗ₖ 1 := by
  rw [genFrac_int]
  exact kron_map _ _

/-- The anchor block rows have determinant `det Inc_𝒜(q)`. -/
theorem scalarBlock_anchor_det (L : Lbl) :
    (blockRows ((scalarBlock u v w).map (genFrac ℚ σ)) (anchorRows ζ L)).det =
      ((incFrac ℚ a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det := by
  rw [scalarBlock_gen, incidence_blockRows, det_kronecker, det_one, one_pow, mul_one,
    Fintype.card_fin, pow_one]

/-- **The minimum `d_p(τ)` of (5.16)** for `P = Inc(q)`, `ord = ord_l`, `ν_τ(q) = Val_{ω^δ}(L)`
and anchor values `ω_a^δ`. -/
def primeMin (l : ℕ) [Fact l.Prime] (δ : ℝ) (ω : LowerPos n → Fin b → ℚ) (L : Lbl) (τ : ℝ)
    (p : LowerPos n) : WithTop ℝ :=
  anchorSpecMin ℚ (ordl l) (realPriority δ b ∘ L.values ω) (scalarBlock u v w) (anchorRows ζ L)
    (realPriority δ b ∘ ω ∘ anchorRows ζ L) τ p

/-- With `1 × 1` blocks, `d_p(τ) = min_a {ν_τ(Inc^(q)_{p,a}) + ω_a^δ}`. -/
theorem primeMin_eq (l : ℕ) [Fact l.Prime] (δ : ℝ) (ω : LowerPos n → Fin b → ℚ) (L : Lbl)
    (τ : ℝ) (p : LowerPos n) :
    primeMin u v w l δ ω L τ p = univ.inf fun j =>
      specGauss (ordl l) (realPriority δ b ∘ L.values ω) τ (hatInc ℚ a₁ a₂ ζ L p j) +
        ↑(realPriority δ b (ω (anchorRows ζ L j))) := by
  have hQ : (scalarBlock u v w).map (genFrac ℚ σ) *
      (blockRows ((scalarBlock u v w).map (genFrac ℚ σ)) (anchorRows ζ L))⁻¹ =
        hatInc ℚ a₁ a₂ ζ L ⊗ₖ 1 := by
    rw [scalarBlock_gen, incidence_blockRows, inv_kronecker, inv_one, ← mul_kronecker_mul,
      Matrix.mul_one]
    rfl
  unfold primeMin anchorSpecMin blockAnchorMin
  rw [hQ]
  refine Finset.inf_congr rfl fun j _ => ?_
  rw [show (univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} from rfl, Finset.inf_singleton,
    kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rfl

/-- **(5.25).** For `g = Ψ_𝒜(q,t)` and every `τ`,
`ν_τ(g_p) = min_a {ν_τ(Inc^(q)_{p,a}) + ω_a^δ} = d_p(τ)`. -/
theorem prime_valuation_path (l : ℕ) [Fact l.Prime] (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Lbl) (τ : ℝ) (p : LowerPos n) :
    specGauss (ordl l) (Sum.elim (realPriority δ b ∘ L.values ω)
        (realPriority δ b ∘ ω ∘ anchorRows ζ L)) τ (psiAnchor ℚ a₁ a₂ ζ L p) =
      primeMin u v w l δ ω L τ p := by
  rw [primeMin_eq u v w l δ ω L]
  exact weightedGaussFrac_linear _ _ (realPriority δ b ∘ ω ∘ anchorRows ζ L) _

/-- **(5.23).** If `Inc_𝒜(q)` is invertible over `ℚ(q)`, there is `ε > 0` such that for every
transcendental `δ ∈ (0, ε)`, `L` is consistent over `𝔽_l` if and only if `𝐝(τ) = ω^δ` for all
sufficiently large `τ`. -/
theorem prime_criteria_finite (ha : (permutationCoxeterSystem n).BruhatLE ζ a₁)
    (ha' : (permutationCoxeterSystem n).BruhatLE ζ a₂) (l : ℕ) [Fact l.Prime]
    (ω : LowerPos n → Fin b → ℚ) (L : Lbl)
    (hdet : ((incFrac ℚ a₁ a₂ ζ).submatrix (anchorRows ζ L) id).det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → Transcendental ℚ δ →
      (IsConsistentOver u v w (ZMod l) ω L ↔
        ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ p, primeMin u v w l δ ω L τ p = ↑(realPriority δ b (ω p))) := by
  obtain ⟨ε, hε, h⟩ := anchor_specialization (K := ℚ) u v w ha ha' L ω (ordl l)
    (ordSeparates_ordl l) one_pos (scalarBlock u v w) (scalarBlock_spec u v w l)
    (by rw [scalarBlock_anchor_det]; exact hdet)
  exact ⟨ε, hε, fun δ h0 hδ ht => (h δ h0 hδ ht).symm⟩

end

end Counting.Spec
